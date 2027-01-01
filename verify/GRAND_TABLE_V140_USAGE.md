<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin `v1.4-usage` Dual Rust / RaisinLang Zero-Arena Pi-v3 Usage Ledger Kernel vs Node.js `@vibe-cafe/vibe-usage` — Unified Grand Table

> **Live Apple Silicon (`aarch64-apple-darwin`) Release & Multi-Arch Measurements (`Wave-25`, `PLT-028` + `X86-025` + `ARM-004` + `VER-026` + `../zenpi#ZPP-024`)**:
> - **Zero-Arena, Zero-Heap, Zero-Libc Multi-Arch Kernel (`stdlib/usage_ledger.rsn` + `stdlib/slab_kernel.rsn`)**: Exports 3 `<= 5`-GPR C-ABI functions (`raisin_usage_normalize`, `raisin_usage_encode_turn`, `raisin_usage_scan_jsonl`) across Linux `x86_64` (`28.3 KiB` `.o`), Linux `aarch64` (`30.6 KiB` `.o`), and Apple Silicon Mach-O `MH_OBJECT` (`29.4 KiB` `.o`, `0` Linux `svc #0`, `0` `x18` clobbers), while keeping freestanding `raisin-pi-arm64` at **`235.8 KiB`** (`<= 256 KiB` budget) and `raisin-pi-mikrotik-arm64.tar` at **`247.5 KiB`** (`<= 512 KiB` budget).
> - **Exact Conservation Law & 0-Byte Cross-Language Parity**: Verified `0`-byte differential parity across **`10,000` turns (`5.09 MiB` Pi-v3 JSONL)** between `zenpi` Pure-Rust (`src/usage_ledger.rs`, `#![forbid(unsafe_code)]`, `opt-level=z LTO`) and `zenpi --features raisin-slab` native Mach-O FFI, AND **100% exact token parity** (`0` warnings, `1` session, exact `input+cacheWrite = 13,298,525`, `cacheRead = 39,989,000`, `output = 3,495,000`, `reasoning = 1,740,100`) when parsed live by upstream `@vibe-cafe/vibe-usage/src/parsers/pi-session-jsonl.js` on Node.js `v22.14.0` — proving zero Anthropic `cacheWrite` double-counting and zero need to ship any JS runtime inside `zenpi` or `raisin-pi`.
> - **Formal Certification**: `Proofs.V25UsageLedgerSoundness.v25_all_sound` (`8` Lean 4.29 theorems over read-only `formal/Specs/Contracts/V25UsageLedgerContracts.lean`, `0 sorry`, `0` custom axioms, certified via `lake build` + external `leanchecker` + `#print axioms`).
> - **Verification**: Mechanically linted via `raisin table --lint-file verify/GRAND_TABLE_V140_USAGE.md` (`1` unified table, competition ranking `1, 1, 3`, independent per-column `🏅 🥈 🥉` medals).

| Runtime / Implementation | 10K-Turn Scan (ms) ↓ | Scan Throughput (MB/s) ↑ | Peak CLI RSS (MiB) ↓ | Parser Heap Alloc (KiB) ↓ | Inline Agent Idle Overhead (B) ↓ | Kernel / Bin Size (KiB) ↓ | Pi-v3 Conservation Parity (%) ↑ | External Crates ↓ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`zenpi` Pure-Rust Zero-DOM (`src/usage_ledger.rs`, `-C opt-level=z LTO`)** | 🏅 `9.47` | 🏅 `537.2` | — | 🏅 `0.0` | `16` | — | 🏅 `100.0` | `16` |
| **`zenpi` Rust + Raisin Native Mach-O FFI (`--features raisin-slab`)** | 🥈 `28.47` | 🥈 `178.7` | 🥈 `12.14` | 🏅 `0.0` | `16` | 🥈 `29.4` | 🏅 `100.0` | `16` |
| **`raisin` Wave-25 Native Mach-O 64K-Stream (`raisin_slab_kernel_arm64.o`)** | 🥉 `30.74` | 🥉 `167.8` | 🏅 `1.63` | 🏅 `0.0` | 🏅 `0` | 🥈 `29.4` | 🏅 `100.0` | 🏅 `0` |
| **`raisin-pi` v1.4-usage Freestanding ARM64 (`MikroTik FROM scratch`)** | — | — | — | 🏅 `0.0` | 🏅 `0` | `235.8` | 🏅 `100.0` | 🏅 `0` |
| **`raisin` Wave-25 Linux x86-64 PIE Object (`raisin_slab_kernel_x86_64.o`)** | — | — | — | 🏅 `0.0` | 🏅 `0` | 🏅 `28.3` | 🏅 `100.0` | 🏅 `0` |
| `@vibe-cafe/vibe-usage` Node.js `v22.14.0` (`pi-session-jsonl.js`, V8 DOM) | `154.87` | `33.3` | 🥉 `103.38` | `22,176.6` | — | — | 🏅 `100.0` | — |
