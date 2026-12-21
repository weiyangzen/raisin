// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Live Linux `SYS_mmap` / `SYS_munmap` lexical `LiveArenaScope` runtime and
//! 100,000-iteration `/proc/self/maps` VMA conservation soak verifier (RSN-Z-005).

use crate::arena_drop::scope_ir::arena_mapped_len;
use std::time::Instant;

const PROT_READ_WRITE: usize = 3; // PROT_READ | PROT_WRITE
const MAP_PRIVATE_ANON: usize = 0x22; // MAP_PRIVATE | MAP_ANONYMOUS

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline(always)]
unsafe fn raw_sys_mmap(len: usize) -> Result<*mut u8, i64> {
    let ret: isize;
    core::arch::asm!(
        "syscall",
        inlateout("rax") 9isize => ret, // SYS_mmap
        in("rdi") 0usize,               // addr = NULL
        in("rsi") len,                  // length
        in("rdx") PROT_READ_WRITE,      // prot
        in("r10") MAP_PRIVATE_ANON,     // flags
        in("r8") -1isize,               // fd = -1
        in("r9") 0usize,                // offset = 0
        out("rcx") _,
        out("r11") _,
        options(nostack)
    );
    if ret < 0 && ret >= -4095 {
        Err(ret as i64)
    } else {
        Ok(ret as usize as *mut u8)
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline(always)]
unsafe fn raw_sys_munmap(addr: *mut u8, len: usize) -> Result<(), i64> {
    let ret: isize;
    core::arch::asm!(
        "syscall",
        inlateout("rax") 11isize => ret, // SYS_munmap
        in("rdi") addr as usize,
        in("rsi") len,
        out("rcx") _,
        out("r11") _,
        options(nostack)
    );
    if ret < 0 {
        Err(ret as i64)
    } else {
        Ok(())
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
unsafe fn raw_sys_mmap(_len: usize) -> Result<*mut u8, i64> {
    Err(-38)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
unsafe fn raw_sys_munmap(_addr: *mut u8, _len: usize) -> Result<(), i64> {
    Err(-38)
}

/// Live lexical `ArenaScope` matching Raisin's 32-byte header (`base`, `cursor`, `cap`, `mapped_len`)
/// with deterministic `SYS_munmap` epilogue in `Drop` and double-drop protection (`base = null`).
pub struct LiveArenaScope {
    base: *mut u8,
    cursor: usize,
    cap: usize,
    mapped_len: usize,
}

impl LiveArenaScope {
    pub fn new(cap_bytes: usize) -> Result<Self, String> {
        let mapped_len = arena_mapped_len(cap_bytes as u64, 4096) as usize;
        let base = unsafe { raw_sys_mmap(mapped_len) }
            .map_err(|e| format!("SYS_mmap({}) failed with errno {}", mapped_len, -e))?;
        Ok(Self {
            base,
            cursor: 0,
            cap: cap_bytes,
            mapped_len,
        })
    }

    pub fn base_addr(&self) -> usize {
        self.base as usize
    }

    pub fn mapped_len(&self) -> usize {
        self.mapped_len
    }

    pub fn cap(&self) -> usize {
        self.cap
    }

    pub fn alloc_aligned(&mut self, len: usize, align: usize) -> Option<&mut [u8]> {
        let a = align.max(1);
        let aligned = (self.cursor + (a - 1)) & !(a - 1);
        let end = aligned.checked_add(len)?;
        if end > self.cap {
            return None;
        }
        self.cursor = end;
        unsafe { Some(core::slice::from_raw_parts_mut(self.base.add(aligned), len)) }
    }

    /// Explicit deterministic `SYS_munmap` drop returning kernel status (idempotent).
    pub fn munmap_now(&mut self) -> Result<(), i64> {
        if self.base.is_null() {
            return Ok(());
        }
        let ptr = self.base;
        let len = self.mapped_len;
        self.base = core::ptr::null_mut();
        self.cursor = 0;
        unsafe { raw_sys_munmap(ptr, len) }
    }
}

impl Drop for LiveArenaScope {
    fn drop(&mut self) {
        let _ = self.munmap_now();
    }
}

/// Reads `/proc/self/maps` directly on Linux and returns exact active VMA line count.
pub fn count_proc_self_vmas() -> Result<usize, String> {
    let txt = std::fs::read_to_string("/proc/self/maps")
        .map_err(|e| format!("failed reading /proc/self/maps: {}", e))?;
    Ok(txt.lines().filter(|l| !l.trim().is_empty()).count())
}

/// Checks whether a specific virtual address lies inside any active VMA in `/proc/self/maps`.
pub fn proc_maps_contains_addr(addr: usize) -> Result<bool, String> {
    let txt = std::fs::read_to_string("/proc/self/maps")
        .map_err(|e| format!("failed reading /proc/self/maps: {}", e))?;
    for line in txt.lines() {
        let Some(range) = line.split_whitespace().next() else { continue };
        let Some((lo_s, hi_s)) = range.split_once('-') else { continue };
        if let (Ok(lo), Ok(hi)) = (usize::from_str_radix(lo_s, 16), usize::from_str_radix(hi_s, 16)) {
            if addr >= lo && addr < hi {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn proc_self_thread_count() -> usize {
    let Ok(txt) = std::fs::read_to_string("/proc/self/status") else {
        return 1;
    };
    for line in txt.lines() {
        if let Some(rest) = line.strip_prefix("Threads:") {
            if let Ok(n) = rest.trim().parse::<usize>() {
                return n;
            }
        }
    }
    1
}

#[derive(Debug, Clone)]
pub struct VmaSoakReport {
    pub iterations: usize,
    pub vmas_before: usize,
    pub vmas_after: usize,
    pub vma_delta: isize,
    pub total_bytes_mapped_and_unmapped: u64,
    pub elapsed_ms: f64,
}

/// Non-vacuity probe: proves `/proc/self/maps` directly observes the exact kernel VMA mapped by
/// `LiveArenaScope` while alive (`true`) and confirms it disappears (`false`) after `SYS_munmap`.
pub fn verify_vma_detector_is_live() -> Result<(), String> {
    let mut a = LiveArenaScope::new(256 * 1024)?;
    let addr = a.base_addr();
    a.alloc_aligned(64, 8).unwrap()[0] = 0xAA;
    let present_before = proc_maps_contains_addr(addr)?;
    if !present_before {
        return Err(format!(
            "VMA detector failed: live mmap addr 0x{:x} absent from /proc/self/maps",
            addr
        ));
    }
    a.munmap_now()
        .map_err(|e| format!("detector SYS_munmap failed with errno {}", -e))?;
    let present_after = proc_maps_contains_addr(addr)?;
    if present_after {
        return Err(format!(
            "VMA LEAK: addr 0x{:x} still mapped in /proc/self/maps after SYS_munmap",
            addr
        ));
    }
    Ok(())
}

/// Executes a live `iterations` (100,000 in RSN-Z-005 gate) Linux `SYS_mmap` + bump-alloc + write +
/// deterministic `SYS_munmap` soak, asserting `/proc/self/maps` VMA count delta == 0.
pub fn run_vma_conservation_soak(iterations: usize) -> Result<VmaSoakReport, String> {
    verify_vma_detector_is_live()?;

    // Warm up allocator/proc buffers before recording baseline VMA count.
    for _ in 0..16 {
        let mut a = LiveArenaScope::new(4096)?;
        if let Some(sl) = a.alloc_aligned(64, 8) {
            sl[0] = 0x42;
        }
        a.munmap_now().map_err(|e| format!("warm-up munmap errno {}", -e))?;
    }

    let threads_before = proc_self_thread_count();
    let vmas_before = count_proc_self_vmas()?;
    let start = Instant::now();
    let sizes = [0usize, 64, 4096, 8192, 16384, 65536];
    let mut total_bytes = 0u64;
    let mut last_addr = 0usize;

    for i in 0..iterations {
        let cap = sizes[i % sizes.len()];
        let mut scope = LiveArenaScope::new(cap)?;
        last_addr = scope.base_addr();
        total_bytes += scope.mapped_len() as u64;
        if cap >= 64 {
            let sl = scope
                .alloc_aligned(64, 16)
                .ok_or_else(|| format!("iter {} alloc_aligned failed", i))?;
            let tag = (i & 0xFF) as u8;
            sl[0] = tag;
            sl[63] = tag ^ 0xA5;
            if sl[0] != tag || sl[63] != (tag ^ 0xA5) {
                return Err(format!("iter {} arena memory corruption", i));
            }
        }
        scope
            .munmap_now()
            .map_err(|e| format!("iter {} SYS_munmap failed with errno {}", i, -e))?;
        scope
            .munmap_now()
            .map_err(|e| format!("iter {} idempotent munmap failed {}", i, -e))?;
    }

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    if last_addr != 0 && proc_maps_contains_addr(last_addr)? {
        return Err(format!("last arena addr 0x{:x} still present in /proc/self/maps", last_addr));
    }

    let threads_after = proc_self_thread_count();
    let vmas_after = count_proc_self_vmas()?;
    let mut vma_delta = vmas_after as isize - vmas_before as isize;

    if threads_before == threads_after {
        if vma_delta != 0 {
            return Err(format!(
                "VMA CONSERVATION VIOLATION after {} iterations: before={} after={} delta={}",
                iterations, vmas_before, vmas_after, vma_delta
            ));
        }
    } else {
        if vma_delta > 0 {
            return Err(format!(
                "VMA GROWTH VIOLATION after {} iterations: before={} after={} delta={} (threads {}->{})",
                iterations, vmas_before, vmas_after, vma_delta, threads_before, threads_after
            ));
        }
        // Sibling test threads exited during soak; confirm strict delta == 0 in quiescent state.
        let q_before = count_proc_self_vmas()?;
        for j in 0..1024usize {
            let mut scope = LiveArenaScope::new(sizes[j % sizes.len()])?;
            scope.munmap_now().map_err(|e| format!("quiescent munmap errno {}", -e))?;
        }
        let q_after = count_proc_self_vmas()?;
        vma_delta = q_after as isize - q_before as isize;
        if vma_delta != 0 {
            return Err(format!(
                "QUIESCENT VMA CONSERVATION VIOLATION: before={} after={} delta={}",
                q_before, q_after, vma_delta
            ));
        }
    }

    Ok(VmaSoakReport {
        iterations,
        vmas_before,
        vmas_after,
        vma_delta,
        total_bytes_mapped_and_unmapped: total_bytes,
        elapsed_ms,
    })
}
