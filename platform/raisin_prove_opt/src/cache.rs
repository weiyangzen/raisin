// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Ring-0 FIPS 180-4 SHA-256 Content-Addressed Per-Function Incremental Cache (0 external crates).

use std::fs;
use std::path::{Path, PathBuf};

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 { msg.push(0); }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in msg.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i*4..i*4+4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
            let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i*4..i*4+4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String {
    let d = sha256(data);
    let mut s = String::with_capacity(64);
    for b in d { s.push_str(&format!("{:02x}", b)); }
    s
}

const CACHE_MAGIC: [u8; 8] = *b"RSNCV33\0";
const CACHE_HEADER_LEN: usize = 8 + 8 + 32; // magic (8) + payload_len (8) + payload_sha256 (32) = 48 bytes

pub struct IncrementalCache {
    dir: PathBuf,
}

impl IncrementalCache {
    pub fn open(dir: impl AsRef<Path>) -> Self {
        let p = dir.as_ref().to_path_buf();
        let _ = fs::create_dir_all(&p);
        Self { dir: p }
    }

    /// P1-08: Verify authenticated `(magic, payload_len, payload_sha256)` cache frame;
    /// automatically evicts truncated or corrupted entries and returns `None`!
    pub fn get(&self, key_hex: &str) -> Option<Vec<u8>> {
        let path = self.dir.join(format!("{}.bin", key_hex));
        let raw = fs::read(&path).ok()?;
        if raw.len() < CACHE_HEADER_LEN || raw[..8] != CACHE_MAGIC {
            let _ = fs::remove_file(&path);
            return None;
        }
        let plen = u64::from_le_bytes(raw[8..16].try_into().ok()?) as usize;
        if raw.len() != CACHE_HEADER_LEN.saturating_add(plen) {
            let _ = fs::remove_file(&path);
            return None;
        }
        let expected_hash = &raw[16..48];
        let payload = &raw[48..];
        let actual_hash = sha256(payload);
        if actual_hash != expected_hash {
            let _ = fs::remove_file(&path);
            return None;
        }
        Some(payload.to_vec())
    }

    /// P1-08: Atomically write authenticated cache frame via temporary sibling + rename.
    pub fn put(&self, key_hex: &str, bytes: &[u8]) {
        let digest = sha256(bytes);
        let mut frame = Vec::with_capacity(CACHE_HEADER_LEN + bytes.len());
        frame.extend_from_slice(&CACHE_MAGIC);
        frame.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        frame.extend_from_slice(&digest);
        frame.extend_from_slice(bytes);
        let final_path = self.dir.join(format!("{}.bin", key_hex));
        let tmp_path = self.dir.join(format!("{}.tmp.{}.bin", key_hex, std::process::id()));
        if fs::write(&tmp_path, &frame).is_ok() {
            let _ = fs::rename(&tmp_path, &final_path);
        }
    }
}
