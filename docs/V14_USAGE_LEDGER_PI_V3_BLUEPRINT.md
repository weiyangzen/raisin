<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin Wave-25 (`v1.4-usage`) — Zero-Arena Pi-v3 Usage Ledger Kernel & Multi-Arch FFI Blueprint

> **Canon ID**: `C-V14-USAGE-LEDGER`
> **Protocol**: `b3ehive v3.5` (`core v2` + `loop v2`, empirical LOC budgets, `dag_ordered`, zero `x86 <-> arm`, zero `ver <-> arm`, zero `.py`, `SPDX-License-Identifier: LicenseRef-MITNC-1.0`, `harbor_storage=off`).
> **Federation Partner**: `../zenpi` (`v6.7`, `zpm#ZPM-025`, `zpp#ZPP-024`, `zpm#ZPM-026`).

## 1. Objective & Carbon Grill Lock-Ins

Deliver an ultra-fast, zero-JS, zero-libc, zero-heap **Pi-v3 Usage-Only Ledger Kernel** in pure RaisinLang (`stdlib/usage_ledger.rsn`) compiled natively across `linux/x86_64`, `linux/aarch64`, and `macos/aarch64` (Apple Silicon Mach-O `MH_OBJECT`), exported via `stdlib/slab_kernel.rsn` into `raisin_slab_kernel*.o` and wired into `tools/raisin_pi/`.

All Carbon `[P0-TRAP]` invariants are strictly locked:
1. **`<= 6` GPR Flat C99 ABI (`E_EXPORT_HEADER_ABI` Safe)**:
   - Zero `MirType::Struct` in `@export` signatures; fixed `[u64; N]` arrays lower to 1 GPR (`const uint64_t*` / `uint64_t*`).
   - `raisin_usage_normalize(raw5: Slice<u64>, out6: inout MutSlice<u64>) -> u64` — **4 GPRs**.
   - `raisin_usage_encode_turn(req: Slice<u8>, out_buf: inout MutSlice<u8>) -> u64` — **4 GPRs** (`req[0..128]` = 16 LE `u64` words `meta16`, `req[128..]` = UTF-8 `str_blob`).
   - `raisin_usage_scan_jsonl(buf: Slice<u8>, out_totals: inout MutSlice<u64>) -> u64` — **4 GPRs**.
2. **Zero `arena` Blocks in `stdlib/usage_ledger.rsn` (`0` Linux `svc #0`, `0` Darwin `x18`)**:
   - No `arena` allocation inside any exported usage function or transitive helper, guaranteeing `emit_arm64_macho_obj` (`ARM-004.sh`) emits **zero** `svc #0` syscalls and **zero** `.bss[24]` `AT_PAGESZ` dependencies.
3. **Exact Pi-v3 Token Accounting Conservation (No Anthropic `cacheWrite` Double-Count)**:
   - Given raw `zenpi` `Usage`: `raw5 = [input_tokens, output_tokens, cache_read_tokens, cache_write_tokens, reasoning_tokens]`.
   - Normalized `out6`:
     - `out6[0] = input_non_cached = sat_sub(sat_sub(input_tokens, cache_read_tokens), cache_write_tokens)`
     - `out6[1] = output_total = max(output_tokens, reasoning_tokens)`
     - `out6[2] = cache_read = cache_read_tokens`
     - `out6[3] = cache_write = cache_write_tokens`
     - `out6[4] = reasoning = reasoning_tokens`
     - `out6[5] = output_non_reasoning = sat_sub(output_total, reasoning_tokens)`
   - Total tokens: `total = out6[0] + out6[1] + out6[2] + out6[3]`.
   - Returns `0` if `total == 0` (no-op skip), else `1`.
4. **Packed `meta16` Layout for `raisin_usage_encode_turn` (`0` Heap, RFC-8259 Escaped)**:
   - `meta16[0]`: `flags` (bit 0 = emit Pi-v3 `"type":"session","version":3` header line before `user`+`assistant` lines)
   - `meta16[1]`: `seq` (monotonic turn index `>= 1` -> `"u-<seq>"`, `"a-<seq>"`, parent `"a-<seq-1>"` or `null`)
   - `meta16[2]`: `started_at_ms` (Unix epoch milliseconds)
   - `meta16[3]`: `completed_at_ms` (Unix epoch milliseconds)
   - `meta16[4..9]`: `raw5` (`input_tokens`, `output_tokens`, `cache_read_tokens`, `cache_write_tokens`, `reasoning_tokens`)
   - `meta16[9]`: `pack(sid_off, sid_len)` (`(off << 32) | len` inside `str_blob`)
   - `meta16[10]`: `pack(cwd_off, cwd_len)` (project basename or sanitized cwd, zero full sensitive path required)
   - `meta16[11]`: `pack(provider_off, provider_len)`
   - `meta16[12]`: `pack(model_off, model_len)`
   - `meta16[13]`: `pack(started_iso_off, started_iso_len)` (UTC ISO-8601 `YYYY-MM-DDTHH:MM:SS.mmmZ`)
   - `meta16[14]`: `pack(completed_iso_off, completed_iso_len)` (UTC ISO-8601 `YYYY-MM-DDTHH:MM:SS.mmmZ`)
   - `meta16[15]`: `reserved` (must be `0`)
   - Returns byte length written to `out_buf` (`> 0`), or `0` on zero-usage skip / buffer overflow / invalid span.
5. **Single-Sweep Zero-DOM Scanner `raisin_usage_scan_jsonl`**:
   - Scans `\n`-delimited JSONL bytes in one forward pass (`0` heap allocs, `0` DOM).
   - Skips non-assistant lines (`type: "session"`, `role: "user"`) in `O(1)` prefix check; on assistant lines with `"usage":{...}`, extracts `"input"`, `"output"`, `"cacheRead"`, `"cacheWrite"`, `"reasoning"`/`"reasoningTokens"`, enforces Pi-v3 `output_non_reasoning = sat_sub(output, reasoning)`, skips zero-score lines, and accumulates into `out_totals[0..6]`:
     - `out_totals[0]`: `turns`
     - `out_totals[1]`: `input_non_cached`
     - `out_totals[2]`: `cache_read`
     - `out_totals[3]`: `cache_write`
     - `out_totals[4]`: `output_non_reasoning`
     - `out_totals[5]`: `reasoning`
   - Returns accumulated `turns` (`out_totals[0]`).

## 2. Wave-25 DAG (`L71..L73`)

| Layer | ID | Role | Depends On | Oracle |
|---|---|---|---|---|
| `L71` | `top#M-028` | `master` | `M-027` | `verify/gates/M-028.sh` |
| `L71` | `plt#PLT-028` | `platform` | `PLT-027`, `top#M-028` | `verify/gates/PLT-028.sh` |
| `L72` | `x86#X86-025` | `leaf` | `X86-024`, `plt#PLT-028` | `verify/gates/X86-025.sh` |
| `L72` | `arm#ARM-004` | `leaf` | `ARM-003`, `plt#PLT-028` | `verify/gates/ARM-004.sh` |
| `L72` | `ver#VER-026` | `leaf` | `VER-025`, `plt#PLT-028` | `verify/gates/VER-026.sh` |
| `L73` | `top#M-029` | `master` | `M-028`, `x86#X86-025`, `arm#ARM-004`, `ver#VER-026` | `verify/gates/M-029.sh` |
