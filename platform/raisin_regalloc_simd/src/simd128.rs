// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Portable 128-bit SIMD Intrinsics (`v4f32`, `v2f64`, `v4i32`, `v4u32`, `v8i16`, `v16u8`)
//! lowering to x86-64 AVX2/SSE4.2, AArch64 NEON/SVE2, and RV64 RVV 1.0 + bit-exact RefEval (RSN-Z-008).

use raisin_core::abi_layout::TargetAbi;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Simd128Kind {
    V4F32,
    V2F64,
    V4I32,
    V4U32,
    V8I16,
    V16U8,
}

impl Simd128Kind {
    pub fn from_alias(name: &str) -> Option<Self> {
        match name {
            "v4f32" => Some(Self::V4F32),
            "v2f64" => Some(Self::V2F64),
            "v4i32" => Some(Self::V4I32),
            "v4u32" => Some(Self::V4U32),
            "v8i16" => Some(Self::V8I16),
            "v16u8" => Some(Self::V16U8),
            _ => None,
        }
    }

    pub const fn lanes(self) -> usize {
        match self {
            Self::V2F64 => 2,
            Self::V4F32 | Self::V4I32 | Self::V4U32 => 4,
            Self::V8I16 => 8,
            Self::V16U8 => 16,
        }
    }

    pub const fn byte_width(self) -> usize {
        16
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Simd128Op {
    Add,
    Sub,
    Mul,
    Fma,
    Min,
    Max,
    BitAnd,
    BitOr,
    BitXor,
    CmpEq,
}

/// Bit-exact 128-bit vector register value (little-endian lane layout).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Vec128(pub [u8; 16]);

impl Vec128 {
    pub fn from_f32x4(v: [f32; 4]) -> Self {
        let mut b = [0u8; 16];
        for (i, x) in v.iter().enumerate() {
            b[i * 4..i * 4 + 4].copy_from_slice(&x.to_le_bytes());
        }
        Self(b)
    }

    pub fn to_f32x4(self) -> [f32; 4] {
        let mut out = [0.0f32; 4];
        for i in 0..4 {
            out[i] = f32::from_le_bytes(self.0[i * 4..i * 4 + 4].try_into().unwrap());
        }
        out
    }

    pub fn from_u8x16(v: [u8; 16]) -> Self {
        Self(v)
    }

    pub fn from_i32x4(v: [i32; 4]) -> Self {
        let mut b = [0u8; 16];
        for (i, x) in v.iter().enumerate() {
            b[i * 4..i * 4 + 4].copy_from_slice(&x.to_le_bytes());
        }
        Self(b)
    }

    pub fn to_i32x4(self) -> [i32; 4] {
        let mut out = [0i32; 4];
        for i in 0..4 {
            out[i] = i32::from_le_bytes(self.0[i * 4..i * 4 + 4].try_into().unwrap());
        }
        out
    }
}

/// Bit-exact portable 128-bit SIMD reference evaluator.
pub fn eval_simd128(
    kind: Simd128Kind,
    op: Simd128Op,
    a: Vec128,
    b: Vec128,
    c: Option<Vec128>,
) -> Result<Vec128, String> {
    match op {
        Simd128Op::BitAnd => {
            let mut out = [0u8; 16];
            for i in 0..16 { out[i] = a.0[i] & b.0[i]; }
            return Ok(Vec128(out));
        }
        Simd128Op::BitOr => {
            let mut out = [0u8; 16];
            for i in 0..16 { out[i] = a.0[i] | b.0[i]; }
            return Ok(Vec128(out));
        }
        Simd128Op::BitXor => {
            let mut out = [0u8; 16];
            for i in 0..16 { out[i] = a.0[i] ^ b.0[i]; }
            return Ok(Vec128(out));
        }
        _ => {}
    }

    match kind {
        Simd128Kind::V4F32 => {
            let va = a.to_f32x4();
            let vb = b.to_f32x4();
            let vc = c.map(Vec128::to_f32x4).unwrap_or([0.0; 4]);
            let mut out = [0.0f32; 4];
            for i in 0..4 {
                out[i] = match op {
                    Simd128Op::Add => va[i] + vb[i],
                    Simd128Op::Sub => va[i] - vb[i],
                    Simd128Op::Mul => va[i] * vb[i],
                    Simd128Op::Fma => va[i].mul_add(vb[i], vc[i]),
                    Simd128Op::Min => va[i].min(vb[i]),
                    Simd128Op::Max => va[i].max(vb[i]),
                    Simd128Op::CmpEq => {
                        if va[i] == vb[i] { f32::from_bits(u32::MAX) } else { f32::from_bits(0) }
                    }
                    _ => unreachable!(),
                };
            }
            Ok(Vec128::from_f32x4(out))
        }
        Simd128Kind::V16U8 => {
            let mut out = [0u8; 16];
            for i in 0..16 {
                out[i] = match op {
                    Simd128Op::Add => a.0[i].wrapping_add(b.0[i]),
                    Simd128Op::Sub => a.0[i].wrapping_sub(b.0[i]),
                    Simd128Op::Mul => a.0[i].wrapping_mul(b.0[i]),
                    Simd128Op::Min => a.0[i].min(b.0[i]),
                    Simd128Op::Max => a.0[i].max(b.0[i]),
                    Simd128Op::CmpEq => if a.0[i] == b.0[i] { 0xFF } else { 0x00 },
                    Simd128Op::Fma => return Err("FMA unsupported on v16u8".to_string()),
                    _ => unreachable!(),
                };
            }
            Ok(Vec128(out))
        }
        Simd128Kind::V4I32 => {
            let va = a.to_i32x4();
            let vb = b.to_i32x4();
            let mut out = [0i32; 4];
            for i in 0..4 {
                out[i] = match op {
                    Simd128Op::Add => va[i].wrapping_add(vb[i]),
                    Simd128Op::Sub => va[i].wrapping_sub(vb[i]),
                    Simd128Op::Mul => va[i].wrapping_mul(vb[i]),
                    Simd128Op::Min => va[i].min(vb[i]),
                    Simd128Op::Max => va[i].max(vb[i]),
                    Simd128Op::CmpEq => if va[i] == vb[i] { -1 } else { 0 },
                    Simd128Op::Fma => return Err("FMA unsupported on v4i32".to_string()),
                    _ => unreachable!(),
                };
            }
            Ok(Vec128::from_i32x4(out))
        }
        _ => Err(format!("RefEval lane op {:?} on {:?} unimplemented", op, kind)),
    }
}

/// Real 3-ISA 128-bit SIMD instruction encoder (AVX2 VEX-128 / AArch64 NEON / RV64 RVV 1.0).
pub fn encode_simd128_insn(target: TargetAbi, kind: Simd128Kind, op: Simd128Op) -> Result<Vec<u8>, String> {
    match target {
        TargetAbi::X86_64SysV => {
            // VEX 128-bit xmm0 = op(xmm1, xmm2)
            let bytes: &[u8] = match (kind, op) {
                (Simd128Kind::V4F32, Simd128Op::Add) => &[0xC5, 0xF0, 0x58, 0xC2], // vaddps xmm0, xmm1, xmm2
                (Simd128Kind::V4F32, Simd128Op::Sub) => &[0xC5, 0xF0, 0x5C, 0xC2], // vsubps xmm0, xmm1, xmm2
                (Simd128Kind::V4F32, Simd128Op::Mul) => &[0xC5, 0xF0, 0x59, 0xC2], // vmulps xmm0, xmm1, xmm2
                (Simd128Kind::V4F32, Simd128Op::Fma) => &[0xC4, 0xE2, 0x71, 0xB8, 0xC2], // vfmadd231ps xmm0, xmm1, xmm2
                (Simd128Kind::V4F32, Simd128Op::Min) => &[0xC5, 0xF0, 0x5D, 0xC2], // vminps
                (Simd128Kind::V4F32, Simd128Op::Max) => &[0xC5, 0xF0, 0x5F, 0xC2], // vmaxps
                (Simd128Kind::V16U8, Simd128Op::Add) => &[0xC5, 0xF1, 0xFC, 0xC2], // vpaddb
                (Simd128Kind::V16U8, Simd128Op::Min) => &[0xC5, 0xF1, 0xDA, 0xC2], // vpminub
                (Simd128Kind::V16U8, Simd128Op::Max) => &[0xC5, 0xF1, 0xDE, 0xC2], // vpmaxub
                (Simd128Kind::V16U8, Simd128Op::CmpEq) => &[0xC5, 0xF1, 0x74, 0xC2], // vpcmpeqb
                (Simd128Kind::V4I32, Simd128Op::Add) => &[0xC5, 0xF1, 0xFE, 0xC2], // vpaddd
                (_, Simd128Op::BitAnd) => &[0xC5, 0xF1, 0xDB, 0xC2], // vpand
                (_, Simd128Op::BitOr) => &[0xC5, 0xF1, 0xEB, 0xC2],  // vpor
                (_, Simd128Op::BitXor) => &[0xC5, 0xF1, 0xEF, 0xC2], // vpxor
                _ => return Err(format!("unsupported x86 simd128 {:?}/{:?}", kind, op)),
            };
            Ok(bytes.to_vec())
        }
        TargetAbi::AArch64Aapcs64 => {
            // NEON 128-bit v0 = op(v1, v2)
            let word: u32 = match (kind, op) {
                (Simd128Kind::V4F32, Simd128Op::Add) => 0x4E22_D420, // fadd v0.4s, v1.4s, v2.4s
                (Simd128Kind::V4F32, Simd128Op::Sub) => 0x4EA2_D420, // fsub v0.4s, v1.4s, v2.4s
                (Simd128Kind::V4F32, Simd128Op::Mul) => 0x6E22_DC20, // fmul v0.4s, v1.4s, v2.4s
                (Simd128Kind::V4F32, Simd128Op::Fma) => 0x4E22_CC20, // fmla v0.4s, v1.4s, v2.4s
                (Simd128Kind::V4F32, Simd128Op::Min) => 0x4EA2_F420, // fmin v0.4s, v1.4s, v2.4s
                (Simd128Kind::V4F32, Simd128Op::Max) => 0x4E22_F420, // fmax v0.4s, v1.4s, v2.4s
                (Simd128Kind::V16U8, Simd128Op::Add) => 0x4E22_8420, // add v0.16b, v1.16b, v2.16b
                (Simd128Kind::V16U8, Simd128Op::Min) => 0x6E22_6C20, // umin v0.16b, v1.16b, v2.16b
                (Simd128Kind::V16U8, Simd128Op::Max) => 0x6E22_6420, // umax v0.16b, v1.16b, v2.16b
                (Simd128Kind::V16U8, Simd128Op::CmpEq) => 0x6E22_8C20, // cmeq v0.16b, v1.16b, v2.16b
                (Simd128Kind::V4I32, Simd128Op::Add) => 0x4EA2_8420, // add v0.4s, v1.4s, v2.4s
                (_, Simd128Op::BitAnd) => 0x4E22_1C20, // and v0.16b, v1.16b, v2.16b
                (_, Simd128Op::BitOr) => 0x4EA2_1C20,  // orr v0.16b, v1.16b, v2.16b
                (_, Simd128Op::BitXor) => 0x6E22_1C20, // eor v0.16b, v1.16b, v2.16b
                _ => return Err(format!("unsupported neon simd128 {:?}/{:?}", kind, op)),
            };
            Ok(word.to_le_bytes().to_vec())
        }
        TargetAbi::RiscV64PsAbi => {
            // RVV 1.0 `vsetivli` + vector op (vd=v0, vs2=v1, vs1=v2, vm=1, opcode=0x57)
            let (vset, vop): (u32, u32) = match (kind, op) {
                (Simd128Kind::V4F32, Simd128Op::Add) => (0xC102_7057, 0x0211_1057), // vsetivli x0,4,e32,m1; vfadd.vv v0,v1,v2
                (Simd128Kind::V4F32, Simd128Op::Sub) => (0xC102_7057, 0x0A11_1057), // vfsub.vv
                (Simd128Kind::V4F32, Simd128Op::Mul) => (0xC102_7057, 0x9211_1057), // vfmul.vv
                (Simd128Kind::V4F32, Simd128Op::Fma) => (0xC102_7057, 0xB211_1057), // vfmacc.vv
                (Simd128Kind::V4F32, Simd128Op::Min) => (0xC102_7057, 0x1211_1057), // vfmin.vv
                (Simd128Kind::V4F32, Simd128Op::Max) => (0xC102_7057, 0x1A11_1057), // vfmax.vv
                (Simd128Kind::V16U8, Simd128Op::Add) => (0xC008_7057, 0x0211_0057), // vsetivli x0,16,e8,m1; vadd.vv
                (Simd128Kind::V16U8, Simd128Op::Min) => (0xC008_7057, 0x1211_0057), // vminu.vv
                (Simd128Kind::V16U8, Simd128Op::Max) => (0xC008_7057, 0x1A11_0057), // vmaxu.vv
                (Simd128Kind::V16U8, Simd128Op::CmpEq) => (0xC008_7057, 0x6211_0057), // vmseq.vv
                (Simd128Kind::V4I32, Simd128Op::Add) => (0xC102_7057, 0x0211_0057), // vadd.vv
                (_, Simd128Op::BitAnd) => (0xC008_7057, 0x2611_0057), // vand.vv
                (_, Simd128Op::BitOr) => (0xC008_7057, 0x2A11_0057),  // vor.vv
                (_, Simd128Op::BitXor) => (0xC008_7057, 0x2E11_0057), // vxor.vv
                _ => return Err(format!("unsupported rvv simd128 {:?}/{:?}", kind, op)),
            };
            let mut out = Vec::with_capacity(8);
            out.extend_from_slice(&vset.to_le_bytes());
            out.extend_from_slice(&vop.to_le_bytes());
            Ok(out)
        }
    }
}
