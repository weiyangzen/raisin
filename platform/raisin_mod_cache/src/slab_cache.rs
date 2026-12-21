// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Single-File Linux `mmap`-Backed `RSNCV34` Content-Addressed Slab Cache (RSN-Z-007).
//! Eliminates the 1-file-per-function inode bottleneck (`cache.rs`) using a single fixed-header
//! `MAP_SHARED` file slab with open-addressed SHA-256 index & tamper-evident integrity checks.

use crate::sha256_zero::sha256;
use std::fs::{File, OpenOptions};
use std::os::unix::io::AsRawFd;
use std::path::Path;

pub const SLAB_MAGIC: &[u8; 8] = b"RSNCV34\0";
const HEADER_SIZE: usize = 64;
const SLOT_SIZE: usize = 80; // 32B key + 8B off + 8B len + 32B payload_sha256

const PROT_RW: usize = 3; // PROT_READ | PROT_WRITE
const MAP_SHARED: usize = 1;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
unsafe fn raw_mmap_file(fd: i32, len: usize) -> Result<*mut u8, i64> {
    let ret: isize;
    core::arch::asm!(
        "syscall",
        inlateout("rax") 9isize => ret, // SYS_mmap
        in("rdi") 0usize,
        in("rsi") len,
        in("rdx") PROT_RW,
        in("r10") MAP_SHARED,
        in("r8") fd as isize,
        in("r9") 0usize,
        out("rcx") _,
        out("r11") _,
        options(nostack)
    );
    if ret < 0 && ret >= -4095 { Err(ret as i64) } else { Ok(ret as usize as *mut u8) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
unsafe fn raw_munmap_file(ptr: *mut u8, len: usize) -> Result<(), i64> {
    let ret: isize;
    core::arch::asm!(
        "syscall",
        inlateout("rax") 11isize => ret, // SYS_munmap
        in("rdi") ptr as usize,
        in("rsi") len,
        out("rcx") _,
        out("r11") _,
        options(nostack)
    );
    if ret < 0 { Err(ret as i64) } else { Ok(()) }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
unsafe fn raw_mmap_file(_fd: i32, _len: usize) -> Result<*mut u8, i64> { Err(-38) }

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
unsafe fn raw_munmap_file(_ptr: *mut u8, _len: usize) -> Result<(), i64> { Err(-38) }

/// Single-file `mmap`-backed `RSNCV34` slab cache with deterministic `SYS_munmap` on `Drop`.
pub struct MmapSlabCache {
    _file: File,
    base: *mut u8,
    total_bytes: usize,
    slot_cap: usize,
    data_start: usize,
}

unsafe impl Send for MmapSlabCache {}

impl MmapSlabCache {
    pub fn open_or_create(path: &Path, slot_cap: usize, payload_cap_bytes: usize) -> Result<Self, String> {
        let slots = slot_cap.next_power_of_two().max(64);
        let data_start = HEADER_SIZE + slots * SLOT_SIZE;
        let raw_total = data_start + payload_cap_bytes.max(65536);
        let total_bytes = (raw_total + 4095) & !4095;

        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .open(path)
            .map_err(|e| format!("open slab {}: {}", path.display(), e))?;
        let existing_len = file
            .metadata()
            .map_err(|e| format!("stat slab: {}", e))?
            .len() as usize;
        let fresh = existing_len < total_bytes;
        if fresh {
            file.set_len(total_bytes as u64)
                .map_err(|e| format!("ftruncate slab: {}", e))?;
        }
        let base = unsafe { raw_mmap_file(file.as_raw_fd(), total_bytes) }
            .map_err(|e| format!("SYS_mmap slab failed errno {}", -e))?;

        let mut cache = Self {
            _file: file,
            base,
            total_bytes,
            slot_cap: slots,
            data_start,
        };
        if fresh || cache.read_magic() != *SLAB_MAGIC {
            cache.init_header();
        }
        Ok(cache)
    }

    fn as_slice(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.base, self.total_bytes) }
    }

    fn as_slice_mut(&mut self) -> &mut [u8] {
        unsafe { core::slice::from_raw_parts_mut(self.base, self.total_bytes) }
    }

    fn read_magic(&self) -> [u8; 8] {
        self.as_slice()[0..8].try_into().unwrap()
    }

    fn init_header(&mut self) {
        let data_start = self.data_start as u64;
        let slot_cap = self.slot_cap as u64;
        let buf = self.as_slice_mut();
        buf[0..HEADER_SIZE + (slot_cap as usize) * SLOT_SIZE].fill(0);
        buf[0..8].copy_from_slice(SLAB_MAGIC);
        buf[8..16].copy_from_slice(&slot_cap.to_le_bytes());
        buf[16..24].copy_from_slice(&data_start.to_le_bytes()); // payload write cursor
        buf[24..32].copy_from_slice(&0u64.to_le_bytes());       // live entry count
    }

    fn payload_cursor(&self) -> usize {
        u64::from_le_bytes(self.as_slice()[16..24].try_into().unwrap()) as usize
    }

    fn set_payload_cursor(&mut self, v: usize) {
        self.as_slice_mut()[16..24].copy_from_slice(&(v as u64).to_le_bytes());
    }

    pub fn entry_count(&self) -> u64 {
        u64::from_le_bytes(self.as_slice()[24..32].try_into().unwrap())
    }

    fn inc_entry_count(&mut self) {
        let n = self.entry_count() + 1;
        self.as_slice_mut()[24..32].copy_from_slice(&n.to_le_bytes());
    }

    fn slot_offset(&self, idx: usize) -> usize {
        HEADER_SIZE + idx * SLOT_SIZE
    }

    pub fn put(&mut self, key: &[u8; 32], payload: &[u8]) -> Result<(), String> {
        let mask = self.slot_cap - 1;
        let start = u64::from_le_bytes(key[0..8].try_into().unwrap()) as usize & mask;
        let mut target_slot = None;
        let mut is_new = false;

        for probe in 0..self.slot_cap {
            let idx = (start + probe) & mask;
            let off = self.slot_offset(idx);
            let slot_len = u64::from_le_bytes(self.as_slice()[off + 40..off + 48].try_into().unwrap());
            if slot_len == 0 {
                target_slot = Some(idx);
                is_new = true;
                break;
            }
            if &self.as_slice()[off..off + 32] == key {
                target_slot = Some(idx);
                break;
            }
        }
        let idx = target_slot.ok_or("RSNCV34 slab index full")?;
        let cur = self.payload_cursor();
        let aligned = (cur + 7) & !7;
        let end = aligned + payload.len();
        if end > self.total_bytes {
            return Err("RSNCV34 slab payload capacity exhausted".to_string());
        }
        let digest = sha256(payload);
        let slot_off = self.slot_offset(idx);
        let buf = self.as_slice_mut();
        buf[aligned..end].copy_from_slice(payload);
        buf[slot_off..slot_off + 32].copy_from_slice(key);
        buf[slot_off + 32..slot_off + 40].copy_from_slice(&(aligned as u64).to_le_bytes());
        buf[slot_off + 40..slot_off + 48].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        buf[slot_off + 48..slot_off + 80].copy_from_slice(&digest);
        self.set_payload_cursor(end);
        if is_new {
            self.inc_entry_count();
        }
        Ok(())
    }

    pub fn get(&self, key: &[u8; 32]) -> Result<Option<Vec<u8>>, String> {
        let mask = self.slot_cap - 1;
        let start = u64::from_le_bytes(key[0..8].try_into().unwrap()) as usize & mask;
        let buf = self.as_slice();

        for probe in 0..self.slot_cap {
            let idx = (start + probe) & mask;
            let off = self.slot_offset(idx);
            let plen = u64::from_le_bytes(buf[off + 40..off + 48].try_into().unwrap()) as usize;
            if plen == 0 {
                return Ok(None);
            }
            if &buf[off..off + 32] == key {
                let poff = u64::from_le_bytes(buf[off + 32..off + 40].try_into().unwrap()) as usize;
                let end = poff.checked_add(plen).ok_or("E_SLAB_CORRUPT: offset overflow")?;
                if poff < self.data_start || end > self.total_bytes {
                    return Err("E_SLAB_CORRUPT: out-of-bounds payload slice".to_string());
                }
                let data = &buf[poff..end];
                let expected = &buf[off + 48..off + 80];
                if sha256(data) != expected {
                    return Err("E_SLAB_CORRUPT: SHA-256 payload mismatch".to_string());
                }
                return Ok(Some(data.to_vec()));
            }
        }
        Ok(None)
    }

    /// Test helper for negative tamper verification: flips 1 bit inside the payload area.
    pub fn flip_payload_bit_for_test(&mut self, key: &[u8; 32]) -> bool {
        let mask = self.slot_cap - 1;
        let start = u64::from_le_bytes(key[0..8].try_into().unwrap()) as usize & mask;
        for probe in 0..self.slot_cap {
            let idx = (start + probe) & mask;
            let off = self.slot_offset(idx);
            let plen = u64::from_le_bytes(self.as_slice()[off + 40..off + 48].try_into().unwrap()) as usize;
            if plen > 0 && &self.as_slice()[off..off + 32] == key {
                let poff = u64::from_le_bytes(self.as_slice()[off + 32..off + 40].try_into().unwrap()) as usize;
                self.as_slice_mut()[poff] ^= 0x01;
                return true;
            }
        }
        false
    }
}

impl Drop for MmapSlabCache {
    fn drop(&mut self) {
        if !self.base.is_null() {
            let _ = unsafe { raw_munmap_file(self.base, self.total_bytes) };
            self.base = core::ptr::null_mut();
        }
    }
}
