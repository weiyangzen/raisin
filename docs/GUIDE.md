# Raisin (`.rsn`) Language Usability & Developer Guide

> **Goal**: Get you reading, writing, proving, and shipping native `.rsn` code in **10 minutes** — without fighting Rust lifetime gymnastics, without writing separate Lean files, and without touching Python or LLVM.
>
> Looking for the formal compiler/ABI specification instead? See [`LANGUAGE_SPEC.md`](LANGUAGE_SPEC.md).

---

## 1. The 60-Second Mental Model

If you already know **C**, **Rust**, or **Lean**, Raisin (`.rsn`) feels immediately familiar because it removes the three biggest day-to-day friction points across all three:

| Pain Point Elsewhere | How Raisin (`.rsn`) Makes It Effortless |
| :--- | :--- |
| **Rust lifetimes (`'a`, `'b`, `RefCell`, `Rc`)** | Lexical `arena ws(65536u64) { ... }`, O(1) `a.reset()`, `lease(a) { ... }`, and `inout` exclusivity — zero lifetime syntax noise, zero UAF. |
| **Manual C/Rust SoA array plumbing** | Declare normal nested `struct Particle { pos: Vec3, vel: Vec3 }`, put it in `Table<Particle>`, index `p[i].pos.x` — Raisin flattens it into 64 B-aligned SIMD columns automatically. |
| **Separate proof language / slow SMT solver** | Write `requires(s.len >= n)` on functions and 1-line `theorem ... := by bv_norm \| dbm_decide \| refl;` right in the same `.rsn` file — checked in `<3 ms`, exportable 1:1 to Lean 4.29. |
| **Slow compile-test loop & external frameworks** | Built-in `@test` and `@expect_trap` + `<5 ms` direct x86-64 ELF64 compilation (`raisin test`, `raisin run`, `raisin build`). |

---

## 2. Quick Hands-On with `examples/`

Build the Ring-0 native CLI once (**~3 seconds**, zero crates.io downloads, zero Python):

```bash
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
export RAISIN=./targets/x86_backend/raisin_x86/target/release/raisin
```

Run the three verified starter programs in [`examples/`](../examples/):

```bash
# 1. Type-check & statically prove bounds/arenas/aliasing/effects (~1 ms)
$RAISIN check examples/

# 2. Check embedded RaisinTT theorems & export 1:1 Lean 4.29 code
$RAISIN prove examples/ --export-lean /tmp/examples.lean

# 3. Execute all @test & @expect_trap functions (RefEval + Native x86-64 differential on Linux)
$RAISIN test examples/ --diff

# 4. Run a standalone `.rsn` program (`--ref` works on macOS/ARM too; omit `--ref` on Linux x86-64 for native ELF64)
$RAISIN run examples/01_basics_types_and_match.rsn --ref

# 5. Compile to an x86-64 AVX-512 ELF64 object file with compile-phase X-Ray timing
$RAISIN build examples/02_arena_soa_and_simd.rsn -o /tmp/ex02.o --emit obj --opt O3 --cpu avx512 --xray
```

Starter walkthroughs:
- [`examples/01_basics_types_and_match.rsn`](../examples/01_basics_types_and_match.rsn) — types, wrapping arithmetic, local SROA structs, `Table<T>` passing, exhaustive `match`, `@verify(strict)` vs `@verify(checked)`, `main()`, and `@test`.
- [`examples/02_arena_soa_and_simd.rsn`](../examples/02_arena_soa_and_simd.rsn) — Auto-SoA `Table<Body>`, portable `v8f32` SIMD (`simd::load`/`fma`/`hsum`), lexical `arena`, `lease`, `reset()`, and C-ABI `@export`.
- [`examples/03_proofs_traps_and_lean.rsn`](../examples/03_proofs_traps_and_lean.rsn) — inline `theorem ... := by refl | bv_norm | dbm_decide;` proofs, Lean 4.29 export, `@test`, and `@expect_trap`.
- [`examples/04_cli_json_tool.rsn`](../examples/04_cli_json_tool.rsn) — multi-file `import stdlib::{str,json,os}`, `.rodata` byte-strings, sub-slices `out[pos..64]`, `const`, and freestanding OS I/O (`effect(io)`).
- [`examples/05_generics_and_payload_enums.rsn`](../examples/05_generics_and_payload_enums.rsn) — `PrimType`-monomorphized generics (`max_prim<T>`, `ArenaBuf<T>`), tagged-union payload `enum` + exhaustive destructuring `match`, `inout Struct`, and `stdlib::hashmap`.
- [`examples/06_design_patterns_and_tui.rsn`](../examples/06_design_patterns_and_tui.rsn) — **all 14 classic & systems design patterns** (`impl` Fluent Builder, Factory, Arena/Lease RAII, Zero-Copy View, Auto-SoA ECS, Adapter/Cursor, FSM, Static Strategy, Command + `RingBuf<T>`, Visitor, Iterator, Observer, `Option<T>`/`Result<T, E>`, Interactive TUI Event Loop with `os::monotonic_ms`/`sleep_ms`/`stdin_read_timeout`/`stdin_raw`; full matrix in [`V04_SPEC_AND_PATTERNS.md`](V04_SPEC_AND_PATTERNS.md)).

---

## 3. Practical `.rsn` Syntax & Ergonomics Cheat Sheet

### 3.1 Numbers, Explicit Widths & Wrapping
Raisin has **no silent mixed-width integer promotions** (a top source of C bugs):

- **Scalar types**: `u8`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `bool`, `void`.
- **Type suffixes on literals**: write `0u64`, `42u32`, `-7i32`, `255u8`, `1.5f32`, `2.5` (defaults to `f64`), `true`/`false`.
- **Explicit casts**: use `as` (`x as u64`, `idx as f32`, `flag as u64`). Casts match exact x86-64 hardware semantics (`i32 -> i64` sign-extends; `NaN as i64` yields `i64::MIN`).
- **Wrapping vs standard ops**:
  - Use `+%`, `-%`, `*%` when you explicitly want modular two's-complement wraparound (hashes, CRCs, counters).
  - Use `+`, `-`, `*` for arithmetic; signed `i32`/`i64` right shift `>>` is arithmetic (sign-preserving), unsigned `u8`/`u32`/`u64` `>>` is logical (zero-filling).
- **Strict booleans & short-circuit logic**: `if` and `while` conditions **must** be `bool` (`if x != 0u32`, never `if x`), and `&&` / `||` / `!` operate strictly on `bool` with true **short-circuit CFG evaluation** (`if i < s.len && s[i] == 42u64` never evaluates `s[i]` when `i >= s.len`, and `d == 0u64 || (x / d) > 5u64` never divides by zero). Bitwise NOT is `~x`.
- **Bidirectional local integer literal inference (`v0.9`)**: Unannotated integer literals infer width from peer operands in comparisons and arithmetic (`0 == n_u32`, `1 +% x_u32`), while top-level `const` declarations strictly enforce exact declared types and representable ranges (rejecting silent truncation like `const X: u8 = 300;` with `E_LIT_OVERFLOW` and mixed suffixes with `E_TYPE_MISMATCH`).
- **`@must_use` return enforcement (`v0.9`)**: Annotate functions or `impl` methods with `@must_use` so callers ignoring a return value fail compile-time check with `E_UNUSED_MUST_USE` (explicitly discard with `let _ = f();`).

### 3.2 Variables, Constants, Byte-Strings, Slices & Sub-Slices
- **Immutable by default**: `let x: u64 = 10u64;` vs mutable `let mut acc: u64 = 0u64;`.
- **Compile-time constants & byte-chars**:
  ```rust
  const MAGIC: u8 = b'R';
  const ELF_HDR: Slice<u8> = b"\x7fELF\n";
  ```
- **Byte-string literals (`.rodata`)**: `"hello\n"` and `b"\x7fELF"` both evaluate to immutable `Slice<u8>` backed by deduplicated read-only `.rodata` blobs (`\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`, `\xHH` escapes).
- **Slices & Sub-Slices (`s[lo..hi]`)**:
  - `Slice<T>` — read-only view (`s[i]` reads; writing fails `E_IMMUT_SLICE`).
  - `MutSlice<T>` — mutable view; mark parameter `inout MutSlice<T>` when the callee needs exclusive no-alias access (unlocks zero-overhead AVX-512/AVX2 auto-vectorization!).
  - **Zero-copy sub-slices**: `s[lo..hi]`, `s[..hi]`, `s[lo..]` create a bounded view `(ptr + lo * elem_bytes, hi - lo)` preserving exact root provenance, arena lifetime (`reset()` invalidation), and immutability while clearing `Aligned64` on non-64B-aligned offsets. Overlapping sub-slices `f(s[0..16], s[4..20])` passed alongside an `inout` parameter are statically rejected (`E_ALIAS_DUPLICATE_INOUT`).
- **`.len` is a field, not a method**: write `s.len` and `table.len` (never `s.len()`).

### 3.3 Structs, `impl` Methods, Generalized `inout`, Generic Enums, `|` Or-Patterns & Hygienic `import`
- **Generalized `inout` (scalars, enums, structs & mutable fields)**:
  ```rust
  fn bump(x: inout u64) -> void effect(pure) { x = x +% 1u64; }
  fn swap_u64(a: inout u64, b: inout u64) -> void effect(pure) {
      let t: u64 = a; a = b; b = t;
  }
  ```
  `inout` works uniformly on **primitive scalars (`u8`/`i32`/`u32`/`i64`/`u64`/`f32`/`f64`/`bool`), unit & payload `enum`s, flat `struct`s, mutable struct fields (`bump(counter.val)`), and arbitrary forwarding chains**. Passing an immutable binding fails `E_IMMUT_ASSIGN`, passing an rvalue fails `E_INOUT_NOT_LVALUE`, aliasing the same variable twice (`swap_u64(x, x)`) fails `E_ALIAS_DUPLICATE_INOUT`, and caller bounds/interval facts are soundly invalidated across every `inout` call!
- **Zero-cost `impl` inherent methods & associated functions**:
  ```rust
  struct Counter { val: u64 }
  impl Counter {
      fn new(start: u64) -> Counter effect(pure) { return Counter { val: start }; }
      fn add(inout self, d: u64) -> void effect(pure) { self.val = self.val +% d; }
      fn get(self) -> u64 effect(pure) { return self.val; }
  }
  ```
  Works for both concrete types (`impl Counter`) and generic types (`impl<T> Option<T>`, `impl<T, E> Result<T, E>`, `impl<T> RingBuf<T>`). Compiles statically to zero-overhead monomorphized direct calls (`Type__method`), zero vtables!
- **Generic & Tagged-Union Payload `enum`s + `|` Or-Patterns**:
  ```rust
  enum Option<T> { Some(T), None }
  enum Key { Quit, Esc, Up, Down }

  match key {
      Key::Quit | Key::Esc => { break; }
      Key::Up | Key::Down => { step(state); }
  }
  ```
  Forgetting any variant is a compile-time error (`E_MATCH_NON_EXHAUSTIVE`); wrong binding counts fail `E_MATCH_PATTERN_ARITY`. Pure unit enums remain zero-overhead 32-bit tags.
- **Hygienic Multi-File `import` & CWD-Independent `stdlib::` Resolution**:
  ```rust
  import stdlib::option;
  import stdlib::result;
  import stdlib::ringbuf;
  import stdlib::os;
  import ./lexer as lex;
  ```
  - **Module-scoped hygiene**: `const`, `fn`, `struct`, and `enum` declarations are scoped per module with local-first shadowing — distinct modules can safely define identical `const` or helper names without `E_DUP_CONST` collisions, and qualify cross-module items via `mod::item` or `alias::item`.
  - **6-step `stdlib::` discovery (works from `/tmp` or any external project directory)**:
    1. CLI flag `--stdlib <dir>` / `--stdlib=<dir>` (supported on `check`, `build`, `prove`, `run`, `test`, `xray`)
    2. Environment variable `RAISIN_STDLIB`
    3. `$RAISIN_ROOT/stdlib`
    4. Directory beside or above the `raisin` executable (`<exe_dir>/stdlib`, `<exe_dir>/../share/raisin/stdlib`, ancestor `stdlib/`)
    5. Entry `.rsn` file ancestor `stdlib/`
    6. Current working directory ancestor `stdlib/`
  - Diamond imports are deduplicated by canonical path; circular imports fail `E_IMPORT_CYCLE` with cross-file caret diagnostics (`--> file.rsn:line:col`).

### 3.4 Loops (`for`, `while`, `loop`, `break`, `continue`)
```rust
for i in 0..n { ... }          // Half-open [0, n)
for i in 0..=n { ... }         // Inclusive [0, n]
for i in 0..n step 8 { ... }   // Strided loop (step must be u64 and non-zero)
while i < n { ... }            // Condition-checked loop
loop {                         // Infinite loop (TUI / state-machine loops)
    if skip { continue; }
    if done { break; }
}
```

### 3.5 Gradual Verification: `@verify(strict)` vs `@verify(checked)`
You **never** have to drop safety to prototype quickly:

- **`@verify(strict)` (default)**: The `<3 ms` static prover must mathematically prove every slice/table/SIMD index is in bounds and every division cannot divide by zero or overflow `INT_MIN / -1`. Result: **zero runtime bounds checks**. In `v0.9`, contracts support constant folding (`requires(s.len >= 4 * 4)`), monotone 2D row-major indexing (`requires(buf.len >= w * h) requires(x < w) requires(y < h)` proves `buf[y * w + x]` without an explicit `w > 0`), tail sub-slice length propagation (`s[6..]`), struct-field contracts (`requires(self.cells.len >= self.w * self.h)`), and by-value `mut`-parameter entry snapshots in `ensures(...)`.
  ```rust
  fn sum(n: u64, s: Slice<u32>) -> u32 effect(pure) requires(s.len >= n) {
      let mut acc: u32 = 0u32;
      for i in 0..n { acc = acc +% s[i]; } // 100% statically proven!
      return acc;
  }
  ```
- **`@verify(checked)` (rapid-prototyping escape hatch)**: Don't want to write a `requires(...)` contract yet? Tag the function `@verify(checked)` and Raisin automatically emits safe runtime trap checks (`ud2`) on any unproven access or division — **still memory-safe, zero UB**, and you can tighten to `@verify(strict)` later when optimizing hot paths.

### 3.6 Zero-Alloc Arenas & Leases
```rust
fn process(src: Slice<u32>, dst: inout MutSlice<u32>, scratch: inout Arena) -> u32
    effect(pure)
    requires(dst.len >= src.len)
{
    lease(scratch) {
        let tmp = scratch.alloc_slice::<u32>(src.len);
        for i in 0..src.len {
            tmp[i] = src[i] ^ 0xA5A5A5A5u32;
            dst[i] = tmp[i];
        }
    }
    scratch.reset(); // O(1) cursor = 0; any use of `tmp` here fails `E_ARENA_USE_AFTER_RESET`!
    return 0u32;
}
```
- **Scoped arenas** (`arena ws(65536u64) { ... }`): allocate slices (`ws.alloc_slice::<T>(n)`) or Auto-SoA tables (`ws.alloc_table::<T>(n)`) with automatic cleanup on scope exit; returning a slice from a local arena is rejected at compile time (`E_ARENA_ESCAPE`).
- **`lease(a) { ... }`**: statically forbids `a.reset()` anywhere inside the leased block (`E_LEASE_RESET`).

### 3.7 Portable SIMD & Auto-Vectorization
- **Automatic vectorization (easiest)**: Write a clean `for i in 0..n` loop over `Table<T>` or `inout MutSlice<f32>` (optionally tag `@fast_math` for FMA/reassociation). At `--opt O3`, Raisin automatically emits 2× unrolled AVX-512 / AVX2 loops with exact masked tails — and if two buffers might alias (`ExternMayAlias`), Raisin automatically inserts a runtime non-overlap guard with exact scalar fallback.
- **Explicit portable SIMD**: Use `v8f32` (runs natively on both AVX2 and AVX-512) or `v16f32` (AVX-512) with `simd::load`, `simd::store`, `simd::broadcast`, `simd::fma`, `simd::hsum`, `simd::fast_min`, `simd::fast_max`, `simd::select`.
  - **Idiom for static SIMD bounds proof**: declare `requires(a.len >= n_vec + 8)` (or `+ 16` for `v16f32`) and loop `for i in 0..n_vec step 8 { let v: v8f32 = simd::load(a, i); ... }`.

### 3.8 Effects & C FFI
- Every function declares its effect: `effect(pure)` (deterministic, no I/O), `effect(mem)` (external memory FFI), or `effect(io)` (full I/O). A `pure` function cannot call `mem`/`io` (`E_EFFECT_VIOLATION`).
- **Export to C / Rust (`v0.9`)**: tag `@export("my_c_symbol")`, emit a matching C99 header with `--emit header -o my_lib.h` (or alongside object emission via `--emit obj --emit-header my_lib.h`), and link PIE-cleanly (`ET_REL` includes `.note.GNU-stack`) with `cc -fPIE -pie`.
- **Orthogonal x86-64 ISA Flags & Symbols (`v0.9`)**: pass `--cpu auto|scalar|avx2|avx512` and fine-grained `--cpu-features +sha,-vpclmul` (e.g. Skylake-SP `--cpu avx512 --cpu-features -sha,-vpclmul`, EPYC Zen 2/3 `--cpu avx2 --cpu-features +sha`, or pure baseline `--cpu scalar` with zero SSE4.2/AVX ops). Add `--symbols` on `ET_EXEC` builds to include `.symtab`/`.strtab` (`_start` + every function) for `nm`/`objdump`/`perf`. Use `--recursion-limit <N>` (default `8192` iterative heap frames) on `raisin run --ref` and `raisin test`.
- **Import from C**: declare `extern "C" fn helper(x: u64) -> u64 effect(io);` (`ET_REL` emits standard `R_X86_64_PLT32` relocations). If two slices came from `extern "C"`, call `disjoint_check(a, b);` before passing both to `inout` parameters.

### 3.9 Embedded Proofs (`RaisinTT`) & Built-In Testing
- **Inline theorems**:
  ```rust
  theorem stride_math : (16 * 4) == 64 := by refl;
  theorem xor_cancel(x: u32, k: u32) : ((x ^ k) ^ k) == x := by bv_norm;
  theorem idx_bound : dbm([(0, 1, -1), (1, 2, 0)] |- (0, 2, -1)) := by dbm_decide;
  ```
  Verify with `raisin prove file.rsn` or export 1:1 to Lean 4.29 via `raisin prove file.rsn --export-lean out.lean`.
- **Built-in tests**: tag zero-arg functions with `@test` (integer-returning tests **must return `0`** to pass; any nonzero return fails `raisin test` with exit code `1`; `-> bool` tests must return `true`), trap tests with `@test @expect_trap`, and negative compiler tests with `@expect_err("E_CODE", line, col)`. Run everything via `raisin test path/ [--stdlib <dir>]`.

---

## 4. Common Compiler Errors & 1-Line Fixes

| Diagnostic Code | Why It Happened | 1-Line Fix |
| :--- | :--- | :--- |
| `E_BOUNDS_UNPROVEN` | `s[i]` wasn't statically proven `< s.len` in `@verify(strict)`. | Add `requires(s.len >= n)` (or `if i < s.len { ... }`), or tag `@verify(checked)` while prototyping. |
| `E_SUBSLICE_BOUNDS_UNPROVEN` | `s[lo..hi]` wasn't statically proven `0 <= lo <= hi <= s.len`. | Add `requires(s.len >= hi)` / `if hi <= s.len` or tag `@verify(checked)`. |
| `E_SIMD_BOUNDS_UNPROVEN` | `simd::load(s, i)` needs proof `i + VL <= s.len`. | Use `requires(s.len >= n_vec + 8)` with `for i in 0..n_vec step 8` (use `+ 16` for `v16f32`). |
| `E_DIV_BY_ZERO_POSSIBLE` | Divisor `d` could be `0`. | Add `requires(d > 0)` or guard with `if d != 0u64 { ... }`. |
| `E_DIV_OVERFLOW_POSSIBLE` | Signed `i32`/`i64` division could hit `INT_MIN / -1`. | Add `requires(d > 0)` (or guard `d != -1i64` / `a != i64_min`). |
| `E_ARENA_USE_AFTER_RESET` | Used a slice/sub-slice/table after `a.reset()` (including via alias/callee). | Read/finish using `s` before `a.reset()`, or allocate fresh after `reset()`. |
| `E_ALIAS_DUPLICATE_INOUT` | Passed aliasing slice/sub-slice/arena roots or the same variable twice to `inout` params (`swap(x, x)` or `f(s[0..16], s[4..20])`). | Pass distinct non-aliasing variables/buffers or prove disjointness via `disjoint_check(a, b);`. |
| `E_INOUT_NOT_LVALUE` | Passed an rvalue/literal (`inc(1u64)`) to an `inout` parameter. | Bind to a `let mut x = ...;` variable first and pass `x`. |
| `E_IMMUT_ASSIGN` | Mutated an immutable `let` binding or passed it to `inout` / `inout self`. | Declare the binding with `let mut`. |
| `E_STDLIB_NOT_FOUND` | Explicit `--stdlib <dir>` path does not exist or `stdlib::` could not be located. | Pass `--stdlib /path/to/raisin/stdlib` or export `RAISIN_STDLIB`. |
| `E_ALIAS_EXTERN_UNCHECKED` | Passed an `extern`-sourced or non-`inout` slice alongside an `inout` param. | Insert `disjoint_check(a, b);` before the call. |
| `E_EXTERN_ABI_UNSUPPORTED` | Used raw `struct`, payload `enum`, `Table<T>`, or generics in `extern "C"`. | Use primitive scalars, `Slice<T>`, `MutSlice<T>`, or `Arena` at C FFI boundaries. |
| `E_GENERIC_CONSTRAINT` | Instantiated a generic with a non-primitive type argument. | Pass a non-void primitive (`u8`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `bool`). |
| `E_IMPORT_CYCLE` | Circular `import` dependency between `.rsn` modules. | Move shared declarations into a lower acyclic module. |
| `E_BINOP_TYPE_MISMATCH` | Mixed integer widths (e.g. `u8 + u64` or unsuffixed mismatch). | Add explicit suffix (`1u64`) or cast (`(a as u64) +% b`). |
| `E_MATCH_NON_EXHAUSTIVE` | `match` on an `enum` or integer missed a variant / `_` arm. | Handle every enum variant explicitly, or add `_ => { ... }` for integers. |
| `E_NO_MAIN` | Built an executable (`ET_EXEC`) or ran `raisin run` on a library/test file with no `fn main`. | Add `fn main() -> i32`, or use `raisin build --emit obj` / `raisin test`. |
| `E_UNUSED_MUST_USE` | Discarded the return value of a `@must_use` function or method. | Bind and inspect the result, or explicitly acknowledge via `let _ = call();`. |
| `E_CONTRACT_UNSUPPORTED` | Used an unsupported shape in `requires`/`ensures` (e.g. `inout` param or symbolic `*%`). | Use non-wrapping `*`/`+`/`-` in contracts and by-value parameters in `ensures`. |
| `E_BAD_MAIN_SIG` | Declared `fn main` with parameters or an unsupported return type (`ET_EXEC`). | Use `fn main() -> i32`, `fn main() -> u64`, or `fn main() -> void` with zero parameters. |
| `E_BINOP_INVALID_TYPE` | Applied `==`/`!=` to a payload `enum` or compound arithmetic (`+=`) to a non-numeric type. | Pattern-match payload `enum` variants with `match`, and apply compound arithmetic only to scalars. |
| `E_CAST_INVALID` | Attempted a direct `f32`/`f64 <-> bool` cast. | Use an explicit comparison (`x != 0.0`) or `if cond { 1.0 } else { 0.0 }`. |
| `E_DUPLICATE_EXPORT` | Multiple functions shared the same `@export("name")` C symbol. | Assign a unique C symbol name to each `@export(...)` function. |

---

## 5. General-Purpose Standard Library & v0.5 Bare-Metal Networking Architecture

### Built-In `stdlib/` Modules (`17` Modules)
- **`stdlib::net`** — `@verify(strict)` `effect(pure)` networking & RFC cryptography:
  - IPv4/peer packing: `net::ipv4_pack(a, b, c, d)`, `net::peer_pack(ip, port)`, `net::peer_ip(peer)`, `net::peer_port(peer)`.
  - 256-entry CRC-16/CCITT-FALSE LUT: `net::crc16_init_table(tbl)`, `net::crc16_ccitt_false(tbl, data, len)`, `net::crc16_ccitt_false_update(...)`, `net::crc16_hsrp_header(tbl, hdr)` (zeroes header bytes `[6..8]`).
  - RFC SipHash-2-4 & MAC normalization: `net::siphash24(k0, k1, data, len)` (Aumasson-Bernstein vectors) and branchless `net::normalize_nonzero_mac(raw)`.
  - RFC BLAKE3-256 & KDF: `net::blake3_hash(data, len, out32)` (single-chunk & multi-chunk Merkle tree), `net::blake3_derive_key(...)`, `net::blake3_derive_key_16(...)`, and `net::hsrp_derive_siphash_key(key_id, master_secret, secret_len) -> SipHashKey128`.
- **`stdlib::option`** (`Option<T>`) & **`stdlib::result`** (`Result<T, E>`) — zero-cost monomorphized generic error/absence ADTs with `impl` methods (`is_some`, `is_none`, `unwrap_or`, `is_ok`, `is_err`, `unwrap_err_or`).
- **`stdlib::ringbuf`** (`RingBuf<T>`) — fixed-capacity arena-backed circular queue (`new`, `push`, `pop`, `is_empty`, `is_full`, `len`) for event/command queues and streaming I/O.
- **`stdlib::os`** — freestanding Linux CLI, file I/O, monotonic timing, interactive terminal, UDP/RPC & process syscalls (`os::arg_count`, `os::arg_len`, `os::arg_copy`, `os::read_file`, `os::write_file`, `os::stdout_write`, `os::stderr_write`, `os::exit`, `os::monotonic_ms`, `os::monotonic_ns`, `os::sleep_ms`, `os::stdin_read_timeout`, `os::stdin_raw`, `os::udp_bind`, `os::udp_local_port`, `os::udp_sendto`, `os::udp_recvfrom`, `os::udp_sendmmsg`, `os::udp_recvmmsg`, `os::udp_poll`, `os::fd_close`, `os::fork`, `os::waitpid` — all `effect(io)`-gated and UAF-checked!).
- **`stdlib::buf`** (`ArenaBuf<T>`) — bounded-slab copy-on-grow generic dynamic buffer (`buf_new`, `buf_push`, `buf_get`, `buf_set`, `buf_view`).
- **`stdlib::str`** — zero-copy byte/UTF-8 scanning & formatting (`str_eq`, `str_starts_with`, `str_find_byte`, `str_trim_ws`, `str_parse_u64`, `str_fmt_u64`, `str_copy`).
- **`stdlib::hashmap`** (`HashMap64`) — open-addressed linear-probing `u64 -> u64` FNV-1a table with power-of-two masking.
- **`stdlib::json`** (`JsonStats`) — zero-copy single-pass JSON structural scanner.
- Plus Wave-1/2 systems modules: `stdlib::slice`, `stdlib::arena`, `stdlib::soa`, `stdlib::simd`, `stdlib::crc`, `stdlib::math`, `stdlib::crypto_hash`, `stdlib::algorithms`.

### v0.5 Zero-Parse LE Byte-Memory, Hardware Rotate & Freestanding UDP/RPC Reference

1. **Unaligned Little-Endian Byte-Memory (`mem::load_u*_le`, `mem::store_u*_le`)**:
   ```rust
   // Reads accept Slice<u8> or MutSlice<u8>; writes require MutSlice<u8> (`E_IMMUT_SLICE` on Slice<u8>)
   let hdr_len: u32 = mem::load_u16_le(pkt, 2u64);      // zero-extended u32, DBM-seeded [0, 65535]
   let seq: u32     = mem::load_u32_le(pkt, 8u64);
   let tag: u64     = mem::load_u64_le(pkt, 16u64);
   mem::store_u16_le(out, 6u64, crc16_val);             // truncates to low 16 bits (`66 [REX] 89`)
   mem::store_u32_le(out, 8u64, seq);
   mem::store_u64_le(out, 16u64, tag);
   ```
   - Under `@verify(strict)`, the DBM prover proves `off + width <= buf.len` statically (`E_BOUNDS_UNPROVEN` otherwise). Under `@verify(checked)`, wrap-safe checks (`cmp off, len; ja trap; sub; cmp width; jb trap`) catch both OOB and `u64` wraparound attacks with `SIGILL`.

2. **Hardware Bit-Rotates & Zero-`MirType` `u64` Hardware Primitives (`v0.5` + `v0.10`)**:
   ```rust
   let r32: u32 = bit::rotr32(x32, 16u32);  // single `ROR r32, imm8` (or `CL` for dynamic shift)
   let l32: u32 = bit::rotl32(x32, k32);    // shift count masked mod 32 (`k & 31`)
   let l64: u64 = bit::rotl64(x64, 13u64);  // single `ROL r64, imm8` (or `CL`)
   let r64: u64 = bit::rotr64(x64, k64);    // shift count masked mod 64 (`k & 63`)

   // v0.10 zero-MirType u64 hardware primitives (AVX-512 64B kmovq / AVX2 2x32B vpmovmskb / Scalar):
   let mask: u64 = simd::eq_mask_u8(buf, off, b'"'); // requires off + 64 <= buf.len; bit i == (buf[off+i] == b'"')
   let pos: u64  = bit::ctz64(mask);                 // `tzcnt` (BMI1) or `bsf + cmove 64` (Scalar); ctz64(0) == 64
   mem::prefetch_r0(table, slot_idx);                // non-faulting `prefetcht0` into L1 for DRAM-bound probes
   ```

3. **Freestanding Linux UDP Batching (`os::udp_*`) & Multi-Worker `SO_REUSEPORT` (`os::fork`/`os::waitpid`)**:
   - `os::monotonic_ns() -> u64` — `CLOCK_MONOTONIC` nanosecond timestamp (`effect(io)`).
   - `os::udp_bind(ipv4_host: u32, port: u32, sockbuf_bytes: u32, reuseport: bool) -> i64` — creates non-blocking IPv4 UDP socket (`SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC`), sets `SO_REUSEPORT` if requested, tunes `SO_RCVBUF`/`SO_SNDBUF`, binds `(ipv4_host, port)` (pass `port = 0u32` for an ephemeral port), returns `fd >= 0` or `-errno`.
   - `os::udp_local_port(fd: i64) -> i64` — queries bound port via `getsockname` (useful after `port = 0u32`).
   - `os::udp_sendto(fd, buf, len, peer)` / `os::udp_recvfrom(fd, buf, out_peer)` — single-datagram non-blocking I/O (`peer = net::peer_pack(ip, port)`).
   - `os::udp_sendmmsg(fd, arena_buf, stride, lens, peers, count)` / `os::udp_recvmmsg(fd, arena_buf, stride, out_lens, out_peers, max_count)` — up to `64` datagrams per syscall (`MSG_DONTWAIT`) with fail-closed `-EINVAL (-22)` checks on `count > 64`, `stride == 0`, overflow-safe `stride * count > arena_buf.len`, and `lens[i] > stride`.
   - `os::udp_poll(fd, timeout_us)` — waits via `ppoll` with `EINTR` retry (`1` readable, `0` timeout, `-errno` error).
   - `os::fd_close(fd)`, `os::fork()`, `os::waitpid(pid)` (`SYS_wait4 = 61` with `EINTR` retry; returns exit code `>= 0`, `-sig` on signal termination, or `-errno`). For `SO_REUSEPORT` worker pools, always call `os::fork()` **before** `os::udp_bind(..., true)` so each worker receives an independent kernel RX queue.

### Self-Hosting & 3-Stage Bit-Exact Bootstrap (`bootstrap/raisin_self/`)
Raisin v0.3 ships a **modular 6-file self-hosted compiler written purely in `.rsn`** under [`bootstrap/raisin_self/`](../bootstrap/raisin_self/):
- `lexer.rsn` — SoA slab layout constants, string pool, and tokenizer
- `parser.rsn` — recursive-descent AST builder into flat `u64` slab nodes
- `prover.rsn` — static effect/loop/duplicate-fn prover + canonical lexicographic symbol-table sort (`canonSort_perm_eq`)
- `codegen_x86.rsn` — direct Ring-0 x86-64 machine-code emitter + freestanding Linux `os::*` syscalls
- `elf64.rsn` — deterministic 3-segment ELF64 `ET_EXEC` writer (`.text` RX + `.rodata` R + `.bss` RW, zero timestamps/paths)
- `main.rsn` — CLI driver & recursive multi-file `import ./` loader

Run a complete 3-stage bit-exact fixed-point bootstrap on any Linux x86-64 host:
```bash
# Stage-0 (Rust Ring-0 `raisin`) -> Stage-1
./targets/x86_backend/raisin_x86/target/release/raisin build \
  bootstrap/raisin_self/main.rsn -o /tmp/raisin-stage1 --emit elf --opt O3 --cpu avx2
chmod +x /tmp/raisin-stage1

# Stage-1 -> Stage-2 (~4.56 ms on Zen 4 / ~8.78 ms on EPYC)
/tmp/raisin-stage1 build bootstrap/raisin_self/main.rsn -o /tmp/raisin-stage2
chmod +x /tmp/raisin-stage2

# Stage-2 -> Stage-3 (bit-exact fixed-point!)
/tmp/raisin-stage2 build bootstrap/raisin_self/main.rsn -o /tmp/raisin-stage3
sha256sum /tmp/raisin-stage2 /tmp/raisin-stage3
cmp /tmp/raisin-stage2 /tmp/raisin-stage3 && echo "Stage-2 == Stage-3 BIT-EXACT!"
```
Both AMD Zen 4 (`50.165`) and AMD EPYC Zen 2 (`50.55`) produce the **exact same cross-host fixed-point SHA-256** (`6a26d5734211ae07cbbd091130071f54e88cf5d0aae2f112cd7134a96c128593`, `131,690` bytes), and `raisin-stage2` compiles unseen external `.rsn` programs (`fib`, `collatz`, freestanding `os::stdout_write` + `Arena` + `SubSlice`) with bit-exact stdout & exit-code parity against Stage-0. Recursive heap-boxed ADTs and an IDE LSP server remain out of scope for Ring-0 v0.3.
