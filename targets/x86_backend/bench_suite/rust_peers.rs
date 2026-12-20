// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Fair Idiomatic Rust (`rustc -C opt-level=3 -C target-cpu=native`) benchmark peers
//! matching B2..B6 bit-for-bit on the same x86-64 CPU.

#[repr(C)]
pub struct ParticleAoS {
    pub x: f32, pub y: f32, pub z: f32,
    pub vx: f32, pub vy: f32, pub vz: f32,
    pub mass: f32,
}

#[repr(C)]
pub struct SphereAoS {
    pub cx: f32, pub cy: f32, pub cz: f32, pub r2: f32,
}

/// B2: Idiomatic Rust AoS particle integration (`&mut [ParticleAoS]`)
#[no_mangle]
pub unsafe extern "C" fn rust_b2_physics_aos(n: usize, dt: f32, ptr: *mut ParticleAoS) {
    let slice = core::slice::from_raw_parts_mut(ptr, n);
    for p in slice.iter_mut() {
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.z += p.vz * dt;
    }
}

/// B3: Idiomatic Rust software CRC32C over u64 slice (without manual inline asm)
#[no_mangle]
pub unsafe extern "C" fn rust_b3_crc32c_sw(n: usize, ptr: *const u64) -> u32 {
    let slice = core::slice::from_raw_parts(ptr, n);
    let mut crc: u32 = 0xFFFF_FFFF;
    for &w in slice {
        for b in w.to_le_bytes() {
            crc ^= b as u32;
            for _ in 0..8 {
                let m = (crc & 1).wrapping_neg();
                crc = (crc >> 1) ^ (0x82F6_3B78 & m);
            }
        }
    }
    crc ^ 0xFFFF_FFFF
}

/// B4: Idiomatic Rust per-call Vec allocation (mirrors Rattle's per-call alloc behavior on fresh 4KiB!)
#[no_mangle]
pub unsafe extern "C" fn rust_b4_vec_alloc_transform(n: usize, src_ptr: *const u32, dst_ptr: *mut u32) -> u32 {
    let src = core::slice::from_raw_parts(src_ptr, n);
    let dst = core::slice::from_raw_parts_mut(dst_ptr, n);
    let mut tmp = vec![0u32; n];
    let mut h: u32 = 2166136261;
    for i in 0..n {
        let v = src[i];
        let mixed = v.wrapping_mul(2654435761) ^ (v >> 16);
        tmp[i] = mixed;
        dst[i] = mixed ^ h;
        h = h.wrapping_mul(16777619) ^ mixed;
    }
    core::hint::black_box(&tmp);
    h
}

/// B5: Idiomatic Rust AoS ray-sphere packet intersection
#[no_mangle]
pub unsafe extern "C" fn rust_b5_ray_sphere_aos(
    n: usize, dx: f32, dy: f32, dz: f32, sp_ptr: *const SphereAoS, out_ptr: *mut f32,
) {
    let spheres = core::slice::from_raw_parts(sp_ptr, n);
    let out = core::slice::from_raw_parts_mut(out_ptr, n);
    for i in 0..n {
        let s = &spheres[i];
        let b = s.cx * dx + s.cy * dy + s.cz * dz;
        let c = s.cx * s.cx + s.cy * s.cy + s.cz * s.cz - s.r2;
        out[i] = b * b - c;
    }
}

/// B6: Idiomatic Rust bytecode stream evaluator
#[no_mangle]
pub unsafe extern "C" fn rust_b6_expr_eval(n: usize, ops_ptr: *const u32, vals_ptr: *const u64) -> u64 {
    let ops = core::slice::from_raw_parts(ops_ptr, n);
    let vals = core::slice::from_raw_parts(vals_ptr, n);
    let mut acc: u64 = 1469598103934665603;
    for i in 0..n {
        let op = ops[i];
        let v = vals[i];
        if op == 0 {
            acc = acc.wrapping_add(v);
        } else if op == 1 {
            acc ^= v.wrapping_mul(1099511628211);
        } else if op == 2 {
            acc = (acc << 7) ^ (acc >> 3) ^ v;
        } else {
            acc = acc.wrapping_sub(v);
        }
    }
    acc
}

/// B8: Idiomatic Rust 4 MiB JSON structural scanner (identical state machine to Raisin & C)
#[no_mangle]
pub unsafe extern "C" fn rust_b8_json_scan(n: usize, data_ptr: *const u8) -> u64 {
    let data = core::slice::from_raw_parts(data_ptr, n);
    let mut objs: u64 = 0;
    let mut arrs: u64 = 0;
    let mut strs: u64 = 0;
    let mut nums: u64 = 0;
    let mut in_str: bool = false;
    let mut esc: bool = false;
    let mut in_num: bool = false;
    for &c in data {
        if in_str {
            if esc {
                esc = false;
            } else if c == b'\\' {
                esc = true;
            } else if c == b'"' {
                in_str = false;
            }
        } else {
            if c == b'"' {
                in_str = true;
                in_num = false;
                strs = strs.wrapping_add(1);
            } else if c == b'{' {
                in_num = false;
                objs = objs.wrapping_add(1);
            } else if c == b'[' {
                in_num = false;
                arrs = arrs.wrapping_add(1);
            } else if c >= b'0' && c <= b'9' {
                if !in_num {
                    in_num = true;
                    nums = nums.wrapping_add(1);
                }
            } else {
                in_num = false;
            }
        }
    }
    (objs << 42) ^ (arrs << 28) ^ (strs << 14) ^ nums
}

/// B9: Idiomatic Rust 262K open-addressing linear-probing FNV-1a HashMap (identical algorithm to Raisin & C)
#[no_mangle]
pub unsafe extern "C" fn rust_b9_hashmap_bench(
    n: usize,
    keys_ptr: *const u64,
    table_ptr: *mut u64,
    cap_mask: u64,
) -> u64 {
    let tbl_words = ((cap_mask.wrapping_add(1)) << 1) as usize;
    let keys = core::slice::from_raw_parts(keys_ptr, n);
    let table = core::slice::from_raw_parts_mut(table_ptr, tbl_words);
    for w in table.iter_mut() {
        *w = 0;
    }
    for &k in keys {
        let v = k ^ 6148914691236517205u64;
        let h = (k ^ 14695981039346656037u64).wrapping_mul(1099511628211u64);
        let mut slot = (h ^ (h >> 32)) & cap_mask;
        loop {
            let idx = (slot << 1) as usize;
            let cur = table[idx];
            if cur == 0 || cur == k {
                table[idx] = k;
                table[idx + 1] = v;
                break;
            }
            slot = slot.wrapping_add(1) & cap_mask;
        }
    }
    let mut acc: u64 = 0;
    for &k in keys {
        let h = (k ^ 14695981039346656037u64).wrapping_mul(1099511628211u64);
        let mut slot = (h ^ (h >> 32)) & cap_mask;
        loop {
            let idx = (slot << 1) as usize;
            let cur = table[idx];
            if cur == k {
                acc ^= table[idx + 1];
                break;
            }
            if cur == 0 {
                break;
            }
            slot = slot.wrapping_add(1) & cap_mask;
        }
    }
    let half = n >> 1;
    for i in 0..half {
        let k = keys[i] ^ 12297829382473034410u64;
        let h = (k ^ 14695981039346656037u64).wrapping_mul(1099511628211u64);
        let mut slot = (h ^ (h >> 32)) & cap_mask;
        loop {
            let idx = (slot << 1) as usize;
            let cur = table[idx];
            if cur == k {
                acc ^= table[idx + 1];
                break;
            }
            if cur == 0 {
                acc = acc.wrapping_add(1);
                break;
            }
            slot = slot.wrapping_add(1) & cap_mask;
        }
    }
    acc
}
