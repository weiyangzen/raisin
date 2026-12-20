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
- **Strict booleans**: `if` and `while` conditions **must** be `bool` (`if x != 0u32`, never `if x`), and `&&` / `||` / `!` operate strictly on `bool` (bitwise NOT is `~x`).

### 3.2 Variables, Slices & Length
- **Immutable by default**: `let x: u64 = 10u64;` vs mutable `let mut acc: u64 = 0u64;`.
- **Slices**:
  - `Slice<T>` — read-only view (`s[i]` reads; writing fails `E_IMMUT_SLICE`).
  - `MutSlice<T>` — mutable view; mark parameter `inout MutSlice<T>` when the callee needs exclusive no-alias access (unlocks zero-overhead AVX-512/AVX2 auto-vectorization!).
- **`.len` is a field, not a method**: write `s.len` and `table.len` (never `s.len()`).

### 3.3 Structs, Auto-SoA `Table<T>`, Enums & Exhaustive `match`
- **Local structs (SROA value semantics)**:
  ```rust
  struct Point { x: i32, y: i32 }
  struct Box2D { min: Point, max: Point }

  let p = Point { x: 2i32, y: 3i32 };
  let mut b = Box2D { min: p, max: Point { x: 8i32, y: 10i32 } };
  b.min.x = 0i32; // Value semantics: `p.x` stays 2!
  ```
- **Passing structs across functions**: in v0.2, pass aggregates across function boundaries via **`Table<T>`** (Auto-SoA) or scalar parameters — direct by-value struct parameters are rejected with `E_STRUCT_VALUE_ABI` so large aggregates are never silently copied on the stack.
- **Enums & exhaustive `match`**:
  ```rust
  enum Op { Add, Sub, Mul, Xor }

  match op {
      Op::Add => { r = a +% b; }
      Op::Sub => { r = a -% b; }
      Op::Mul => { r = a *% b; }
      Op::Xor => { r = a ^ b; }
  }
  ```
  Forgetting any variant is a compile-time error (`E_MATCH_NON_EXHAUSTIVE`). Integer `match` supports literal arms plus `_ => { ... }`.

### 3.4 Loops
```rust
for i in 0..n { ... }          // Half-open [0, n)
for i in 0..=n { ... }         // Inclusive [0, n]
for i in 0..n step 8 { ... }   // Strided loop (step must be u64 and non-zero)
while i < n { ... }            // General loop
```

### 3.5 Gradual Verification: `@verify(strict)` vs `@verify(checked)`
You **never** have to drop safety to prototype quickly:

- **`@verify(strict)` (default)**: The `<3 ms` static prover must mathematically prove every slice/table/SIMD index is in bounds and every division cannot divide by zero or overflow `INT_MIN / -1`. Result: **zero runtime bounds checks**.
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
- **Export to C / Rust**: tag `@export("my_c_symbol")`, compile with `raisin build file.rsn --emit obj -o file.o`, and link directly with `gcc` / `clang` / `rustc`.
- **Import from C**: declare `extern "C" fn helper(x: u64) -> u64 effect(io);` (`ET_REL` emits standard `R_X86_64_PLT32` relocations). If two slices came from `extern "C"`, call `disjoint_check(a, b);` before passing both to `inout` parameters.

### 3.9 Embedded Proofs (`RaisinTT`) & Built-In Testing
- **Inline theorems**:
  ```rust
  theorem stride_math : (16 * 4) == 64 := by refl;
  theorem xor_cancel(x: u32, k: u32) : ((x ^ k) ^ k) == x := by bv_norm;
  theorem idx_bound : dbm([(0, 1, -1), (1, 2, 0)] |- (0, 2, -1)) := by dbm_decide;
  ```
  Verify with `raisin prove file.rsn` or export 1:1 to Lean 4.29 via `raisin prove file.rsn --export-lean out.lean`.
- **Built-in tests**: tag zero-arg functions returning `0u64` on success with `@test`, trap tests with `@test @expect_trap`, and negative compiler tests with `@expect_err("E_CODE", line, col)`. Run everything via `raisin test path/`.

---

## 4. Common Compiler Errors & 1-Line Fixes

| Diagnostic Code | Why It Happened | 1-Line Fix |
| :--- | :--- | :--- |
| `E_BOUNDS_UNPROVEN` | `s[i]` wasn't statically proven `< s.len` in `@verify(strict)`. | Add `requires(s.len >= n)` (or `if i < s.len { ... }`), or tag `@verify(checked)` while prototyping. |
| `E_SIMD_BOUNDS_UNPROVEN` | `simd::load(s, i)` needs proof `i + VL <= s.len`. | Use `requires(s.len >= n_vec + 8)` with `for i in 0..n_vec step 8` (use `+ 16` for `v16f32`). |
| `E_DIV_BY_ZERO_POSSIBLE` | Divisor `d` could be `0`. | Add `requires(d > 0)` or guard with `if d != 0u64 { ... }`. |
| `E_DIV_OVERFLOW_POSSIBLE` | Signed `i32`/`i64` division could hit `INT_MIN / -1`. | Add `requires(d > 0)` (or guard `d != -1i64` / `a != i64_min`). |
| `E_ARENA_USE_AFTER_RESET` | Used a slice/table after `a.reset()` (including via alias/callee). | Read/finish using `s` before `a.reset()`, or allocate fresh after `reset()`. |
| `E_ALIAS_DUPLICATE_INOUT` | Passed the same slice/table/arena twice to `inout` params (`f(x, x)`). | Pass distinct buffers/arenas, or make read-only parameters non-`inout` `Slice<T>`. |
| `E_ALIAS_EXTERN_UNCHECKED` | Passed two `extern`-sourced mutable slices to `inout` params. | Insert `disjoint_check(a, b);` before the call. |
| `E_STRUCT_VALUE_ABI` | Passed a `struct` directly as a function parameter. | Pass a `Table<MyStruct>` (Auto-SoA) or pass scalar fields directly. |
| `E_BINOP_TYPE_MISMATCH` | Mixed integer widths (e.g. `u8 + u64` or unsuffixed mismatch). | Add explicit suffix (`1u64`) or cast (`(a as u64) +% b`). |
| `E_MATCH_NON_EXHAUSTIVE` | `match` on an `enum` or integer missed a variant / `_` arm. | Handle every enum variant explicitly, or add `_ => { ... }` for integers. |

---

## 5. Honest Current Scope (v0.2) & Self-Hosting Roadmap

### What Works Great Today
- Numerical, physics, DSP, ray-tracing, hashing/CRC, parsing, and scratch-arena systems kernels compiled directly to x86-64 / AVX2 / AVX-512 ELF64 (`ET_EXEC` standalone binaries or `ET_REL` `.o` files linked into C/Rust).
- Native inline proofs (`RaisinTT`) + Lean 4.29 export + built-in 5-way differential `@test` / `@expect_trap` suites.

### Not Yet Implemented in v0.2
- No heap-allocated standard collections (`String`, `Vec<T>`, `HashMap<K, V>`) or generic functions (`fn foo<T>`).
- No byte-string literals (`"..."` / `b"..."` → `Slice<u8>`) or `.rodata` section emission yet.
- No multi-file `import` syntax (multi-module builds currently link `.o` files via `--emit obj`).
- No built-in `argc`/`argv` or OS file-I/O stdlib wrappers yet (file/terminal I/O currently goes through `extern "C"`).
- No recursive/boxed ADTs (`enum Expr { Add(Box<Expr>, Box<Expr>) }`) and no LSP / IDE plugin yet.

### Can Raisin Self-Host Like C (`gcc`/`tcc`) and Java (`javac`)?
**Not yet in v0.2** — the current compiler (`~12.6K` LOC core, `0` external crates) is written in Ring-0 Rust — **but its architecture is explicitly designed to self-host cleanly**. Because the compiler core already uses flat arena indices (`ExprId`, `StmtId`, `VReg`, `BlockId`) with zero LLVM and zero GC, reaching a full 3-stage bootstrap (`Stage-0 Rust` → `Stage-1 .rsn` → `Stage-2 .rsn` bit-identical ELF64) requires exactly **5 concrete additions**:

1. **Byte-string literals & `.rodata` ELF64 emission**: `b"..."` / `"..."` lowered to `Slice<u8>` in a read-only ELF64 segment (needed for lexer keywords, diagnostic strings, and ELF headers).
2. **`argc`/`argv` + minimal OS file I/O**: pass Linux startup `argc`/`argv` into `main` and provide tiny `read_file`/`write_file` wrappers (either via direct Linux syscalls or a 50-line `extern "C"` runtime shim).
3. **Sub-slice views (`s[lo..hi]`) & growable `ArenaBuf<T>`**: needed for token streams, AST/MIR tables, and variable-length machine-code byte buffers on arbitrary input sizes.
4. **Multi-file `import` resolution**: allow splitting a self-hosted compiler cleanly across `lexer.rsn`, `parser.rsn`, `prover.rsn`, `asm_x86.rsn`, and `elf64.rsn`.
5. **Lightweight tagged-union / `inout Struct` ergonomics** (optional quality-of-life; flat `enum Tag` + `Table<Node>` already works identically to the current Rust `AstArena`).
