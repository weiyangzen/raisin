# Wave-2 Zero-Python Silicon X-Ray (`r4_50165` / `avx512`)

- **Host**: `sansha-MotherBoard-Series` (`AMD Ryzen 9 7945HX with Radeon Graphics`)
- **Target ISA**: `avx512`
- **Driver Verification**: P1-03 NaN-safe (`!isfinite`), full-column untouched-region checks, canary tails, odd remainder sizes (`513`, `65537`, `131075`, `524288`), ABBA/BAAB interleaved ordering.

## Workload Compile & Disassembly X-Ray (`O3`, `ET_REL`)

| Workload | Compile (µs) | Code (B) | Static Proven Mem Ops | Vec Loops | Disasm Insts | Stack Spills (%) | SIMD Ops | Branches |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `b2_physics` | `232` | `640` | `9/9` | `1` | `122` | `27 (22.1%)` | `49` | `9` |
| `b3_checksum` | `208` | `682` | `2/2` | `0` | `145` | `44 (30.3%)` | `2` | `13` |
| `b4_arena_lz` | `270` | `351` | `3/3` | `0` | `86` | `28 (32.6%)` | `0` | `10` |
| `b5_raytrace` | `261` | `723` | `5/5` | `1` | `139` | `34 (24.5%)` | `59` | `9` |
| `b6_exprc` | `274` | `327` | `2/2` | `0` | `77` | `22 (28.6%)` | `0` | `14` |

## Roofline Bandwidth & Parity Summary

- **B2 SoA Physics**: `745.03 µs` (`202.67 GB/s`, AI `0.1667`, parity max_err `0.00e0` across `[513, 65536, 65537]`)
- **B3 CRC32C**: `4 KiB = 0.148 µs`, `4 MiB = 119.68 µs` (`35.05 GB/s`, bit-exact parity across 12 lengths `0..524288`)
- **B5 Ray-Sphere**: `300.70 µs` (`139.49 GB/s`, AI `0.6500`, parity max_err `1.83e-4` across `[513, 65536, 65537]`)

---

# Wave-2 Zero-Python Silicon X-Ray (`r4_5055` / `avx2`)

- **Host**: `sansha-desktop` (`AMD EPYC 7B12 64-Core Processor`)
- **Target ISA**: `avx2`
- **Driver Verification**: P1-03 NaN-safe (`!isfinite`), full-column untouched-region checks, canary tails, odd remainder sizes (`513`, `65537`, `131075`, `524288`), ABBA/BAAB interleaved ordering.

## Workload Compile & Disassembly X-Ray (`O3`, `ET_REL`)

| Workload | Compile (µs) | Code (B) | Static Proven Mem Ops | Vec Loops | Disasm Insts | Stack Spills (%) | SIMD Ops | Branches |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `b2_physics` | `650` | `585` | `9/9` | `1` | `118` | `27 (22.9%)` | `40` | `9` |
| `b3_checksum` | `700` | `682` | `2/2` | `0` | `145` | `44 (30.3%)` | `2` | `13` |
| `b4_arena_lz` | `653` | `351` | `3/3` | `0` | `86` | `28 (32.6%)` | `0` | `10` |
| `b5_raytrace` | `749` | `479` | `5/5` | `1` | `103` | `34 (33.0%)` | `21` | `7` |
| `b6_exprc` | `892` | `327` | `2/2` | `0` | `77` | `22 (28.6%)` | `0` | `14` |

## Roofline Bandwidth & Parity Summary

- **B2 SoA Physics**: `1519.21 µs` (`99.39 GB/s`, AI `0.1667`, parity max_err `0.00e0` across `[513, 65536, 65537]`)
- **B3 CRC32C**: `4 KiB = 0.280 µs`, `4 MiB = 236.62 µs` (`17.73 GB/s`, bit-exact parity across 12 lengths `0..524288`)
- **B5 Ray-Sphere**: `745.71 µs` (`56.25 GB/s`, AI `0.6500`, parity max_err `1.83e-4` across `[513, 65536, 65537]`)
