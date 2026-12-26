<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Carbon Grill Report — Raisin v0.9 (Wave-10, `b3ehive v3.3`) Refactor Blueprint

- **Auditor**: Non-Author `Carbon v0.9 Refactor Blueprint Auditor` (`Gemini Carbon High`)
- **Target**: `docs/V09_REFACTOR_BLUEPRINT.md` cross-checked line-by-line against `raisin_core`, `raisin_prove_opt`, `stdlib/`, `raisin_x86`, `raisin_verify`, and `verify/gates/`.
- **Summary**: **7 `[P0-TRAP]`**, **5 `[P1-ADJUST]`**, **2 `[P2-NOTE]`** — **ALL 14 RESOLVED AND LOCKED** into `docs/V09_REFACTOR_BLUEPRINT.md` and the 4 `b3ehive v3.3` stack blueprints prior to implementation.

---

## `[P0-TRAP]` Resolutions (7/7 Locked)

1. **`#14` Short-Circuit Prover Preservation**:
   - *Trap*: Unconditional 3-block value-diamond `merge_bb` before `If`/`While` causes `meet_in_place` to erase `lhs` and `rhs` `cmp_defs`, breaking `if i < t.len && t[i] == 7u8` in `@verify(strict)`.
   - *Resolution*: Add control-flow `FnLower::lower_cond(eid, true_bb, false_bb)` for `If`/`While` (`And` chains `lhs -> mid_bb -> rhs -> true_bb` with no `merge_bb`; `Or` chains `lhs -> true_bb / mid_bb -> rhs`; `Not` swaps `true_bb`/`false_bb`). Use 3-block value diamond ONLY in value contexts (`let`/`return`/args), and invert `cmp_defs` on `UnaryOp::Not` in `prover.rs`. Keep `MirInst::Binary { op: BinOp::Or }` legal for `MatchPat::Or`.
2. **`#14` Frozen Diagnostic Code**:
   - *Trap*: Blueprint wrote `E_BOOL_OP_NON_BOOL`, whereas frozen `mir.rs:2750`, `tests/frontend/twins/p0_04_logic_*`, `MUT-14`, and `M-001.sh` enforce `E_LOGIC_NON_BOOL` anchored at binary operator span `sp`.
   - *Resolution*: Emit `E_LOGIC_NON_BOOL` at binary span `sp` in both `lower_cond` and value-diamond `And`/`Or` lowering.
3. **`#11`/`#16` By-Value `mut` Parameter Snapshot & `inout` Rejection in `ensures`**:
   - *Trap*: `fn evil(mut x: u64) ensures(result >= x) { x = 0; return 0; }` overwrites `p.vreg` in-place, passing callee `ensures` and injecting false caller facts.
   - *Resolution*: In `FnLower::lower_fn`, snapshot `p.vreg` immutably when `p.is_mut && !p.is_inout` and bind `self.vars` to a `Copy` local vreg. Reject referencing `inout` parameter names inside `ensures(...)` with `E_CONTRACT_UNSUPPORTED`. Audited 282 existing `requires`/`ensures` clauses across repo: 0 breakage.
4. **`#12` `MulWrap` Soundness & Nested-Loop `w_pos`**:
   - *Trap*: `*%` (`MulWrap`) can wrap mod $2^{64}$ (`2^32 *% 2^32 == 0`), making `ProductBound` unsound; checking `iv_w.lo >= 1` fails standard `for y in 0..rows { for x in 0..cols { t[y * cols + x] } }` where `iv(cols).lo == 0`.
   - *Resolution*: Reject `*%` in contracts with `E_CONTRACT_UNSUPPORTED`. Accept ONLY mathematical non-wrapping `Mul` (`*`) for `ProductBound` (and at call sites verify non-wrapping `Mul` product or `i128::checked_mul` interval check). Prove `w > 0` via `iv_w.lo >= 1 || (iv_x.lo >= 0 && proves_diff(x, w, -1))` plus propagate `b.lo = b.lo.max(a.lo + 1)` on `a < b`.
5. **`#10` `disasm_oracle.rs` Parity**:
   - *Trap*: `disasm_oracle.rs:722-732` calls `emit_elf64_exec` on `main`-less `stdlib/net.rsn` & `tests/v05/pos_byte_mem_rot.rsn`.
   - *Resolution*: Update `disasm_oracle.rs` to test `emit_elf64_obj` + assert `emit_elf64_exec.is_err()` on `main`-less modules, and test `emit_elf64_exec` on `examples/04_cli_json_tool.rsn` & `examples/05_generics_and_payload_enums.rsn`.
6. **`#7` AVX2 16-YMM Register Budget**:
   - *Trap*: 8-block ChaCha20 cannot fit in 16 YMMs (`ymm0..ymm15`) without stack spills because AVX2 lacks `vprold`.
   - *Resolution*: Lock **4-block (256B/iter) dual-group interleaved row-wise YMM** (`ymm0..ymm3` blocks 0–1, `ymm4..ymm7` blocks 2–3, `ymm8..ymm9` shift scratch, `ymm10..ymm11` `vpshufb` masks, `ymm12..ymm15` base state — truly 0 stack spills in the 20-round hot loop) + **2-block (128B) YMM tail** + **1-block (64B) XMM tail** + **`vzeroupper`**, paired with 2-way 64-bit `MUL+ADC` Poly1305.
7. **`#9` Exact `--emit header` C-ABI Mapping & `--symbols` `ET_EXEC` Virtual `st_value`**:
   - *Trap*: Raisin's `compute_fn_abi` passes `Slice<T>` as 2 GPRs / `(rax, rdx)` struct return, `Table<S>` as `(void* const* cols, uint64_t len)`, `inout Prim` as `T*`, and by-value aggregates as pointer/sret; `ET_EXEC` symbols require virtual address `text_vaddr + stub_len + fi.offset` + valid `Shdr` entries.
   - *Resolution*: Emit exact `compute_fn_abi` C prototypes (`E_EXPORT_HEADER_ABI` for unsupported `Arena`/by-value `Struct`/`Enum` exports), preserve `@export` reachability when `--emit header` is set, and emit `st_value = 0x401000 + stub_len + fi.offset` + `_start` + `.null/.text/.rodata/.bss/.symtab/.strtab/.shstrtab` `Shdr`s on `--symbols`.

---

## `[P1-ADJUST]` & `[P2-NOTE]` Resolutions (7/7 Locked)

8. **`#6` STUN Interop**: Keep `stun_handle_binding_base` name (and `stun_handle_binding_fast`); branch order: (1) `req_len == 20` plain RFC 8489 (`resp_off + 32 <= resp.len`), (2) `req_len >= 64` exact existing SHA-NI+PCLMUL fast path (0 regression), (3) sequential TLV walk from byte 20 for `req_len >= 24`, fail-closed (`return 0u64`) whenever `MI-SHA256` (`0x001C`) or `MI` (`0x0008`) is present and unauthenticated.
9. **`#8` `@must_use` & LHS Literal Inference**: Check BOTH `ExprKind::Call` and `ExprKind::MethodCall` in `StmtKind::ExprStmt`, storing `Attr::MustUse(Span)` on `FnDef.attrs` so `mono.rs` clones it automatically. Peek/lower `rhs` first when `lhs` is unsuffixed `IntLit` (or `Neg(IntLit)`) so `0 == n_u32` and `rc == -1` infer cleanly.
10. **`#18` Strict `const` Edge Cases**: Special-case `UnaryOp::Neg(IntLit)` for `i32::MIN`/`i64::MIN`; reject mixed-suffix binary ops (`1u64 + 2u8`) with `E_TYPE_MISMATCH`.
11. **`#17` Iterative `RefEval` Heap Stack**: Preserve `frame_args` + `caller_inout_vregs` (`is_val_inout || Val::Agg`) write-back on `Return`; unwind entire `Vec<EvalFrame>` on `OsOp::Exit`; raise global step cap to `250_000_000`.
12. **`#7` Unified `CpuFeatures::detect_host()`**: Single `.split_whitespace()` `/proc/cpuinfo` detector (`avx512f && avx512bw && avx512vl && bmi2`, `avx2`, `sha_ni`, `vpclmulqdq`, `pclmulqdq`, `sse4_2`); gate `crc32q` on `features.crc32` (`false` on pure `--cpu scalar`); intersect `--cpu all` tiers with host `sha_ni`/`vpclmul`.
13. **`#15` Parser `;` Recovery & `diag::render_diagnostics`**: Consume trailing `;` when `parse_stmt()` or top-level item parser returns `None` and `self.kind() == TokenKind::Semi`; add `diag::render_diagnostics` deduplicating `(code, span, message)`.
14. **`#11`/`#9`/`#13` Precision Lock-Ins**: Fold `ContractExpr` inside `FnLower::lower_contract` using hygienic `self.const_vals`; track `ConstBool` exact interval `0`/`1`; emit 0-byte `.note.GNU-stack` in `emit_elf64_obj`; sort `.rs` paths lexicographically from `CARGO_MANIFEST_DIR` in `build.rs` with `cargo:rerun-if-changed=`.
