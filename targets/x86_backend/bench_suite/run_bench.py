#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Raisin B1-B7 End-to-End CPU Benchmark + perf stat X-Ray Harness (x86-64 Linux)."""
import argparse
import json
import os
import pathlib
import statistics
import subprocess
import tempfile
import time


def run(cmd, cwd=None, check=True):
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=check)


def time_cmd_ms(cmd, repeats=9):
    times = []
    for _ in range(repeats):
        t0 = time.perf_counter()
        run(cmd)
        times.append((time.perf_counter() - t0) * 1000.0)
    return round(statistics.median(times), 3)


def gen_synthetic_sources(tmpdir: pathlib.Path, n_funcs: int):
    # Generate matching Raisin (.rsn), Rust (.rs), and C (.c) ~n_funcs * 10 LOC programs
    rsn = ["module bench_compile;\n"]
    rs = []
    c = ["#include <stdint.h>\n"]
    for i in range(n_funcs):
        rsn.append(
            f"fn f_{i}(x: u64, y: u64) -> u64 effect(pure) {{\n"
            f"    let a = (x +% {i + 1}u64) ^ (y *% 3u64);\n"
            f"    let b = (a << 2u64) +% (x >> 1u64);\n"
            f"    return (a ^ b) +% {i * 7 + 5}u64;\n"
            f"}}\n"
        )
        rs.append(
            f"#[inline(never)] fn f_{i}(x: u64, y: u64) -> u64 {{\n"
            f"    let a = x.wrapping_add({i + 1}) ^ y.wrapping_mul(3);\n"
            f"    let b = (a << 2).wrapping_add(x >> 1);\n"
            f"    (a ^ b).wrapping_add({i * 7 + 5})\n"
            f"}}\n"
        )
        c.append(
            f"__attribute__((noinline)) uint64_t f_{i}(uint64_t x, uint64_t y) {{\n"
            f"    uint64_t a = (x + {i + 1}ULL) ^ (y * 3ULL);\n"
            f"    uint64_t b = (a << 2) + (x >> 1);\n"
            f"    return (a ^ b) + {i * 7 + 5}ULL;\n"
            f"}}\n"
        )
    rsn.append("fn main() -> u64 effect(pure) {\n    let mut s: u64 = 0u64;\n")
    rs.append("fn main() {\n    let mut s: u64 = 0;\n")
    c.append("int main(void) {\n    uint64_t s = 0;\n")
    for i in range(n_funcs):
        rsn.append(f"    s = s +% f_{i}(s, {i}u64);\n")
        rs.append(f"    s = s.wrapping_add(f_{i}(s, {i}));\n")
        c.append(f"    s += f_{i}(s, {i}ULL);\n")
    rsn.append("    return s & 127u64;\n}\n")
    rs.append("    std::process::exit((s & 127) as i32);\n}\n")
    c.append("    return (int)(s & 127);\n}\n")

    p_rsn = tmpdir / f"syn_{n_funcs}.rsn"
    p_rs = tmpdir / f"syn_{n_funcs}.rs"
    p_c = tmpdir / f"syn_{n_funcs}.c"
    p_rsn.write_text("".join(rsn))
    p_rs.write_text("".join(rs))
    p_c.write_text("".join(c))
    return p_rsn, p_rs, p_c


def bench_compile_b1(raisin_bin: str, cpu_flag: str, tmpdir: pathlib.Path):
    out = {}
    for label, n_funcs in [("small_300loc", 40), ("med_2000loc", 300)]:
        p_rsn, p_rs, p_c = gen_synthetic_sources(tmpdir, n_funcs)
        cache_dir = tmpdir / f"cache_{label}"
        cache_dir.mkdir(exist_ok=True)

        # Warm cache once for incremental test
        run([raisin_bin, "build", str(p_rsn), "-o", str(tmpdir / "r_inc.elf"), "--opt", "O3", "--cpu", cpu_flag, "--cache-dir", str(cache_dir)])
        r_inc = time_cmd_ms([raisin_bin, "build", str(p_rsn), "-o", str(tmpdir / "r_inc.elf"), "--opt", "O3", "--cpu", cpu_flag, "--cache-dir", str(cache_dir)], 9)
        r_o0 = time_cmd_ms([raisin_bin, "build", str(p_rsn), "-o", str(tmpdir / "r_o0.elf"), "--opt", "O0", "--cpu", cpu_flag], 9)
        r_o3 = time_cmd_ms([raisin_bin, "build", str(p_rsn), "-o", str(tmpdir / "r_o3.elf"), "--opt", "O3", "--cpu", cpu_flag], 9)

        # Verify emitted standalone ELF64 binary executes natively and matches C exit code!
        run(["gcc", "-O0", str(p_c), "-o", str(tmpdir / "c_o0.elf")])
        ec_r = subprocess.run([str(tmpdir / "r_o3.elf")]).returncode
        ec_c = subprocess.run([str(tmpdir / "c_o0.elf")]).returncode
        if ec_r != ec_c:
            raise RuntimeError(f"B1 ELF64 parity mismatch on {label}: raisin={ec_r} vs gcc={ec_c}")

        # Capture Raisin internal compile-phase X-Ray
        xray_res = json.loads(run([raisin_bin, "build", str(p_rsn), "-o", str(tmpdir / "r_x.elf"), "--opt", "O3", "--cpu", cpu_flag, "--xray"]).stdout.strip())

        rustc_o0 = time_cmd_ms(["rustc", "-C", "opt-level=0", str(p_rs), "-o", str(tmpdir / "rs_o0.elf")], 5)
        rustc_o3 = time_cmd_ms(["rustc", "-C", "opt-level=3", "-C", "target-cpu=native", str(p_rs), "-o", str(tmpdir / "rs_o3.elf")], 5)
        gcc_o0 = time_cmd_ms(["gcc", "-O0", str(p_c), "-o", str(tmpdir / "c_o0.elf")], 5)
        gcc_o3 = time_cmd_ms(["gcc", "-O3", "-march=native", str(p_c), "-o", str(tmpdir / "c_o3.elf")], 5)

        out[label] = {
            "raisin_inc_ms": r_inc,
            "raisin_o0_ms": r_o0,
            "raisin_o3_ms": r_o3,
            "rustc_o0_ms": rustc_o0,
            "rustc_o3_ms": rustc_o3,
            "gcc_o0_ms": gcc_o0,
            "gcc_o3_ms": gcc_o3,
            "speedup_vs_rustc_o0": round(rustc_o0 / max(r_o0, 0.01), 2),
            "speedup_vs_rattle_10x_goal": round((rustc_o0 / 10.0) / max(r_o0, 0.01), 2),
            "speedup_vs_rattle_100ms_inc": round(100.0 / max(r_inc, 0.01), 2),
            "elf_exit_code": ec_r,
            "xray": xray_res,
        }
    return out


def bench_proof_b7(raisin_bin: str, tmpdir: pathlib.Path, threads: int):
    lean_file = tmpdir / "b7_1000_theorems.lean"
    # Time RaisinTT parallel batch (1000 theorems)
    tt_times = []
    tt_json = None
    for _ in range(9):
        t0 = time.perf_counter()
        res = run([raisin_bin, "prove", "--bench", "1000", "--threads", str(threads), "--export-lean", str(lean_file)])
        tt_times.append((time.perf_counter() - t0) * 1000.0)
        tt_json = json.loads(res.stdout.strip())
    tt_wall_ms = round(statistics.median(tt_times), 3)
    tt_kernel_ms = round(tt_json["elapsed_us"] / 1000.0, 3)

    # Time Lean 4.29 checking the EXACT same exported 1000 theorems (if `lean` is present!)
    lean_bin = os.path.expanduser("~/.elan/bin/lean")
    if not os.path.exists(lean_bin):
        lean_bin = "lean"
    lean_ms = None
    try:
        ltimes = []
        for _ in range(3):
            t0 = time.perf_counter()
            run([lean_bin, str(lean_file)])
            ltimes.append((time.perf_counter() - t0) * 1000.0)
        lean_ms = round(statistics.median(ltimes), 2)
    except Exception as e:
        lean_ms = None
        tt_json["lean_error"] = str(e)

    return {
        "theorems": 1000,
        "threads": threads,
        "raisintt_kernel_ms": tt_kernel_ms,
        "raisintt_wall_ms": tt_wall_ms,
        "lean4_wall_ms": lean_ms,
        "speedup_vs_lean4": round(lean_ms / max(tt_wall_ms, 0.01), 2) if lean_ms else None,
        "detail": tt_json,
    }


def collect_perf_stat(driver_bin: str, which: str):
    try:
        res = subprocess.run(
            ["perf", "stat", "-x,", "-e", "cycles,instructions,branches,branch-misses,L1-dcache-load-misses", "taskset", "-c", "0", driver_bin, which],
            text=True, capture_output=True, check=False,
        )
        metrics = {}
        for line in res.stderr.splitlines():
            parts = line.split(",")
            if len(parts) >= 3:
                val, ev = parts[0].strip(), parts[2].strip()
                if val.isdigit():
                    metrics[ev] = int(val)
        if "cycles" in metrics and "instructions" in metrics and metrics["cycles"] > 0:
            metrics["ipc"] = round(metrics["instructions"] / metrics["cycles"], 3)
        if "branches" in metrics and "branch-misses" in metrics and metrics["branches"] > 0:
            metrics["branch_miss_pct"] = round(100.0 * metrics["branch-misses"] / metrics["branches"], 3)
        return metrics
    except Exception:
        return {}


def collect_disasm_xray(obj_path: str):
    """Privilege-free x86-64 disassembly X-Ray: total instructions, [rbp-...] stack spills, vector ops."""
    try:
        out = run(["objdump", "-d", "-M", "intel", obj_path]).stdout
        insts, spills, simd_ops, branches = 0, 0, 0, 0
        for line in out.splitlines():
            if "\t" not in line:
                continue
            parts = line.split("\t")
            if len(parts) < 3:
                continue
            asm = parts[2].strip()
            if not asm or asm.startswith("nop"):
                continue
            insts += 1
            if "[rbp-" in asm or "[rbp+" in asm:
                spills += 1
            if "zmm" in asm or "ymm" in asm or "k1" in asm:
                simd_ops += 1
            if asm.startswith(("j", "cmov")):
                branches += 1
        return {
            "insts": insts,
            "stack_spills": spills,
            "spill_pct": round(100.0 * spills / max(insts, 1), 1),
            "simd_ops": simd_ops,
            "branches": branches,
        }
    except Exception:
        return {}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", required=True)
    ap.add_argument("--cpu", default="avx512", choices=["avx512", "avx2", "scalar"])
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--tag", default="cycle1")
    args = ap.parse_args()

    root = pathlib.Path(args.repo_root).resolve()
    raisin_bin = str(root / "targets/x86_backend/raisin_x86/target/release/raisin")
    bench_dir = root / "targets/x86_backend/bench_suite"
    wl_dir = root / "benchmarks/workloads"

    with tempfile.TemporaryDirectory(prefix="raisin_bench_") as td:
        tmpdir = pathlib.Path(td)
        # 1. Compile all 5 Raisin workloads directly to ELF64 .o objects (NO gcc!)
        objs = []
        workload_xrays = {}
        disasm_xrays = {}
        for name in ["b2_physics", "b3_checksum", "b4_arena_lz", "b5_raytrace", "b6_exprc"]:
            src = wl_dir / f"{name}.rsn"
            obj = tmpdir / f"{name}.o"
            r = run([raisin_bin, "build", str(src), "-o", str(obj), "--emit", "obj", "--opt", "O3", "--cpu", args.cpu, "--xray"])
            workload_xrays[name] = json.loads(r.stdout.strip())
            disasm_xrays[name] = collect_disasm_xray(str(obj))
            objs.append(str(obj))

        # 2. Compile fair Rust peers staticlib (`rustc -O3 -C target-cpu=native`)
        rust_lib = tmpdir / "librust_peers.a"
        run(["rustc", "--crate-type=staticlib", "-C", "opt-level=3", "-C", "target-cpu=native",
             str(bench_dir / "rust_peers.rs"), "-o", str(rust_lib)])

        # 3. Link driver.c + Raisin .o + librust_peers.a
        driver_bin = tmpdir / "bench_driver"
        run(["gcc", "-O3", "-march=native", str(bench_dir / "driver.c"), *objs, str(rust_lib),
             "-lm", "-ldl", "-lpthread", "-o", str(driver_bin)])

        # 4. Run pinned B2-B6 ABBA/BAAB native execution benchmark + parity check
        drv_res = run(["taskset", "-c", "0", str(driver_bin), "all"])
        exec_data = json.loads(drv_res.stdout)

        # 5. Collect hardware perf stat X-Ray per kernel (when kernel perf_event_paranoid allows)
        perf_xray = {k: collect_perf_stat(str(driver_bin), k) for k in ["b2", "b3", "b4", "b5", "b6"]}

        # 6. Run B1 Compile Speed Suite
        b1_data = bench_compile_b1(raisin_bin, args.cpu, tmpdir)

        # 7. Run B7 Better-Lean Proof-Checking Speed Suite (`RaisinTT vs Lean 4.29`)
        threads = os.cpu_count() or 8
        b7_data = bench_proof_b7(raisin_bin, tmpdir, min(threads, 16))

        cpu_model = "unknown"
        for line in run(["lscpu"]).stdout.splitlines():
            if "Model name" in line or "型号名称" in line:
                for sep in (":", "："):
                    if sep in line:
                        cpu_model = line.split(sep, 1)[1].strip()
                        break
                break
        host_info = {
            "hostname": run(["hostname"]).stdout.strip(),
            "cpu_model": cpu_model,
            "cpu_flag": args.cpu,
            "tag": args.tag,
        }

        report = {
            "host": host_info,
            "b1_compile": b1_data,
            "exec": exec_data,
            "b7_proof": b7_data,
            "workload_compile_xray": workload_xrays,
            "disasm_xray": disasm_xrays,
            "perf_xray": perf_xray,
        }
        pathlib.Path(args.out_json).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(args.out_json).write_text(json.dumps(report, indent=2))
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
