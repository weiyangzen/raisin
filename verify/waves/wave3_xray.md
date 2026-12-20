# Wave-3 Zero-Python Silicon X-Ray (`v03_50_165` / `avx512`)

- **Host**: `sansha-MotherBoard-Series` (`AMD Ryzen 9 7945HX with Radeon Graphics`)
- **Target ISA**: `avx512`
- **Driver Verification**: P1-03 NaN-safe (`!isfinite`), full-column untouched-region checks, canary tails, odd remainder sizes (`513`, `65537`, `131075`, `524288`), ABBA/BAAB interleaved ordering, plus `B6-Rand`, `B8` (4 MiB JSON), `B9` (262K HashMap), and `B10` (3-Stage Self-Host).

## Workload Compile & Disassembly X-Ray (`O3`, `ET_REL`)

| Workload | Compile (µs) | Code (B) | Static Proven Mem Ops | Vec Loops | Disasm Insts | Loop Spills | Total Stack Ops (%) | SIMD Ops | Branches |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `b2_physics` | `190` | `655` | `9/9` | `1` | `125` | `0` | `27 (21.6%)` | `49` | `8` |
| `b3_checksum` | `286` | `1114` | `2/2` | `0` | `213` | `18` | `34 (16.0%)` | `46` | `15` |
| `b4_arena_lz` | `174` | `300` | `3/3` | `0` | `83` | `0` | `27 (32.5%)` | `0` | `9` |
| `b5_raytrace` | `168` | `682` | `5/5` | `1` | `134` | `0` | `34 (25.4%)` | `51` | `8` |
| `b6_exprc` | `214` | `257` | `2/2` | `0` | `61` | `0` | `20 (32.8%)` | `0` | `10` |
| `b8_json_scan` | `982` | `560` | `1/1` | `0` | `149` | `9` | `29 (19.5%)` | `0` | `25` |
| `b9_hashmap` | `1005` | `796` | `2/11` | `0` | `215` | `19` | `43 (20.0%)` | `0` | `30` |

## Roofline Bandwidth & Parity Summary

- **B2 SoA Physics**: `772.07 µs` (`195.57 GB/s`, AI `0.1667`, parity max_err `0.00e0` across `[513, 65536, 65537]`)
- **B3 CRC32C**: `4 KiB = 0.076 µs`, `4 MiB = 51.51 µs` (`81.43 GB/s`, bit-exact parity across 12 lengths `0..524288`)
- **B5 Ray-Sphere**: `312.67 µs` (`134.15 GB/s`, AI `0.6500`, parity max_err `1.95e-4` across `[513, 65536, 65537]`)
