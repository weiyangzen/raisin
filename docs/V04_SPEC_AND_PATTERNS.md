<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin v0.4 Specification Addendum & Design-Pattern Coverage Matrix

Raisin `v0.4` resolves GitHub issues `#1`–`#5` and expands general-purpose systems and application **design-pattern coverage** with zero runtime overhead, zero external crates, zero Python, and full static safety proofs (`i128`-DBM + `@r` Arena provenance + exclusivity + `effect` lattice).

## 1. Issue `#1`–`#5` Resolutions

| Issue | Problem | Raisin `v0.4` Solution |
| --- | --- | --- |
| **#1** | Missing monotonic clock & timed stdin for interactive terminal apps | Added `os::monotonic_ms() -> u64` (`clock_gettime(CLOCK_MONOTONIC)`), `os::sleep_ms(ms: u64) -> i64` (`nanosleep` + `EINTR`), `os::stdin_read_timeout(timeout_ms: u64, dst: inout MutSlice<u8>) -> i64` (`ppoll` + `read` + `EINTR`), and `os::stdin_raw(on: bool) -> i64` (`ioctl(TCGETS/TCSETS)` with `.bss` saved termios), plus deterministic `RefEval` stubs and prover `effect(io)` / UAF checks. |
| **#2** | `inout` scalar parameters silently dropped write-back | Unified pass-by-pointer & `InoutWriteBack` across ALL value types (`Prim` scalars, unit/payload `Enum`, `Struct`, mutable struct fields `inc(s.x)`, and forwarding chains). Enforces `E_IMMUT_ASSIGN`, `E_INOUT_NOT_LVALUE`, `E_ALIAS_DUPLICATE_INOUT`, prover caller-fact invalidation, and optimizer `const_ints`/`copy_map`/coalesce invalidation across `inout` calls. |
| **#3** | `raisin test` ignored nonzero integer returns from `@test fn -> u64` | `test_runner.rs` now fails loudly with nonzero exit code whenever an integer-returning `@test` returns `!= 0` (matching the `0 = pass, nonzero = fail` convention across `stdlib/`/`tests/`/`examples/` while keeping `-> bool` `false` failure and full `RefEval == Native` differential verification). |
| **#4** | Cross-module `const` name collisions (`E_DUP_CONST`) | Upgraded `module_loader.rs` to per-module hygienic canonical mangling (`__m<idx>__<name>`) for non-entry `const`, `fn`, `struct`, and `enum` definitions with local-first shadowing, qualified `mod::item` / `alias::item` resolution, and local-variable shadowing preservation. |
| **#5** | `stdlib::` discovery failed outside the Raisin repository | Implemented 6-step CWD-independent `resolve_stdlib_dir`: (1) CLI `--stdlib <dir>` / `--stdlib=<dir>`, (2) `RAISIN_STDLIB`, (3) `RAISIN_ROOT/stdlib`, (4) `current_exe()` sibling/share/ancestor `stdlib/`, (5) entry-file ancestors, (6) CWD ancestors — wired across `check`, `build`, `prove`, `run`, `test`, and `xray`. |

## 2. Language Ergonomics & Design-Pattern Coverage (14 Patterns)

Raisin `v0.4` adds zero-cost **`impl [TypeParams] Type { fn method([inout|mut] self, ...) }`** inherent methods & associated constructors (`Type::new(...)`), **generic `enum` monomorphization** (`Option<T>`, `Result<T, E>`), **`loop { ... }`**, and **`match` `|` or-patterns** (`b'q' | b'Q' | 27u8 => ...`, `State::Menu | State::Over(_) => ...`).

| # | Pattern Category | Design Pattern | Idiomatic `.rsn` Mechanism | Verified Reference |
| --- | --- | --- | --- | --- |
| 1 | Creational | **Fluent Builder** | `impl GameConfig { fn new(); fn with_dims(self, ...) -> GameConfig }` | `examples/06_design_patterns_and_tui.rsn` |
| 2 | Creational | **Factory / Static Constructor** | `Type::new(...)`, `Cursor::from_slice(...)`, `RingBuf::<T>::new(...)` | `stdlib/ringbuf.rsn`, `examples/06_design_patterns_and_tui.rsn` |
| 3 | Creational / RAII | **Arena & Lease Scope Guard** | `arena ws(cap) { lease(ws) { ... } }` + generation UAF proofs | `stdlib/arena.rsn`, `examples/06_design_patterns_and_tui.rsn` |
| 4 | Structural | **Zero-Copy View / Flyweight** | `buf[lo..hi]` provenance-preserving `SubSlice` + `.rodata` LUTs | `stdlib/str.rsn`, `examples/06_design_patterns_and_tui.rsn` |
| 5 | Structural / DOP | **Auto-SoA ECS Facade** | `Table<T>` flat columnar layout + AVX2/AVX-512 SIMD | `examples/02_arena_soa_and_simd.rsn`, `examples/06_design_patterns_and_tui.rsn` |
| 6 | Structural | **Adapter / Cursor Wrapper** | `struct ByteCursor { src: Slice<u8>, pos: u64 }` + `impl` | `examples/06_design_patterns_and_tui.rsn` |
| 7 | Behavioral | **Finite State Machine (FSM)** | Tagged-union payload `enum GameState` + exhaustive `match` + `\|` | `examples/06_design_patterns_and_tui.rsn` |
| 8 | Behavioral | **Static Strategy (Zero VTable)** | Payload `enum Scorer` + `impl Scorer { fn compute(self, n) }` | `examples/06_design_patterns_and_tui.rsn` |
| 9 | Behavioral | **Command + Circular Queue** | `enum Cmd` + `stdlib/ringbuf.rsn` (`RingBuf<T>`) | `stdlib/ringbuf.rsn`, `examples/06_design_patterns_and_tui.rsn` |
| 10 | Behavioral | **Visitor / AST Evaluator** | Payload `enum Expr` + exhaustive destructuring `match` | `examples/05_generics_and_payload_enums.rsn`, `examples/06_design_patterns_and_tui.rsn` |
| 11 | Behavioral | **Iterator** | `impl ByteCursor { fn next(inout self) -> Option<u8> }` | `examples/06_design_patterns_and_tui.rsn` |
| 12 | Behavioral | **Observer / Event Bus Fan-Out** | `Event` dispatch updating multiple `inout` telemetry/score sinks | `examples/06_design_patterns_and_tui.rsn` |
| 13 | Error Handling | **`Option<T>` & `Result<T, E>`** | Monomorphized `stdlib/option.rsn` & `stdlib/result.rsn` | `stdlib/option.rsn`, `stdlib/result.rsn` |
| 14 | Systems / I/O | **Interactive TUI Event Loop** | `loop` + `os::monotonic_ms`/`sleep_ms`/`stdin_read_timeout`/`stdin_raw` | `stdlib/os.rsn`, `examples/06_design_patterns_and_tui.rsn` |
