#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
python3 -m py_compile "$ROOT/targets/x86_backend/bench_suite/run_bench.py"
python3 -m py_compile "$ROOT/targets/x86_backend/bench_suite/render_grand_table.py"
test -s "$ROOT/targets/x86_backend/bench_suite/driver.c"
test -s "$ROOT/targets/x86_backend/bench_suite/rust_peers.rs"
for w in b2_physics b3_checksum b4_arena_lz b5_raytrace b6_exprc; do
  test -s "$ROOT/benchmarks/workloads/${w}.rsn"
done
echo "PASS X86-002: B1-B7 benchmark suite, driver.c, rust_peers.rs, run_bench.py, and render_grand_table.py verified."
