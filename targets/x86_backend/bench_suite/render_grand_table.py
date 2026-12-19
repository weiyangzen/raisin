#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deterministic Single-Table Per-Column Medal (🏅 🥈 🥉) Grand Table Generator & Verifier.

Strictly enforces:
- table_count == 1 (ONE unified Markdown table: Rows = Systems/Versions, Columns = Metrics)
- Every comparable numeric column independently ranked with 🏅 (1st), 🥈 (2nd), 🥉 (3rd)
  using standard competition ranking (1, 1, 3) following each column's arrow (↓ or ↑).
"""
import argparse
import json
import pathlib
import sys

COLUMNS = [
    ("compile_small_ms", "B1 Cold 300L (ms) ↓", "min", "{:.2f}"),
    ("compile_med_ms", "B1 Cold 2KL (ms) ↓", "min", "{:.2f}"),
    ("compile_inc_ms", "B1 Incr (ms) ↓", "min", "{:.2f}"),
    ("b2_physics_us", "B2 SoA Physics (µs) ↓", "min", "{:.1f}"),
    ("b3_crc4k_us", "B3 CRC 4KiB (µs) ↓", "min", "{:.3f}"),
    ("b3_crc4m_us", "B3 CRC 4MiB (µs) ↓", "min", "{:.1f}"),
    ("b4_arena4k_us", "B4 Fresh 4KiB Arena (µs) ↓", "min", "{:.3f}"),
    ("b5_raytrace_us", "B5 RayTrace (µs) ↓", "min", "{:.1f}"),
    ("b6_exprc_us", "B6 ExprC (µs) ↓", "min", "{:.1f}"),
    ("b7_proof_ms", "B7 1K Proofs (ms) ↓", "min", "{:.2f}"),
]

MEDALS = {1: "🏅 ", 2: "🥈 ", 3: "🥉 "}


def rank_column(values, direction):
    indexed = [(i, v) for i, v in enumerate(values) if v is not None]
    indexed.sort(key=lambda iv: iv[1], reverse=(direction == "max"))
    ranks = {}
    prev_val = None
    prev_rank = 0
    for pos, (row_idx, val) in enumerate(indexed, start=1):
        if prev_val is not None and abs(val - prev_val) <= 1e-9:
            r = prev_rank
        else:
            r = pos
            prev_val = val
            prev_rank = r
        ranks[row_idx] = r
    return ranks


def build_rows_from_receipts(receipts):
    rows = []
    # Add each Raisin cycle receipt as a row
    for label, d in receipts:
        b1s = d["b1_compile"]["small_300loc"]
        b1m = d["b1_compile"]["med_2000loc"]
        ex = d["exec"]
        b7 = d["b7_proof"]
        rows.append({
            "name": f"**{label}**",
            "compile_small_ms": b1s["raisin_o3_ms"],
            "compile_med_ms": b1m["raisin_o3_ms"],
            "compile_inc_ms": b1m["raisin_inc_ms"],
            "b2_physics_us": ex["b2_physics"]["raisin_us"],
            "b3_crc4k_us": ex["b3_checksum"]["raisin_4k_us"],
            "b3_crc4m_us": ex["b3_checksum"]["raisin_4m_us"],
            "b4_arena4k_us": ex["b4_arena_4k"]["raisin_arena_us"],
            "b5_raytrace_us": ex["b5_raytrace"]["raisin_us"],
            "b6_exprc_us": ex["b6_exprc"]["raisin_us"],
            "b7_proof_ms": b7["raisintt_wall_ms"],
        })

    # Add fair peer baselines from the latest receipt on the exact same CPU
    _, ref = receipts[-1]
    b1s = ref["b1_compile"]["small_300loc"]
    b1m = ref["b1_compile"]["med_2000loc"]
    ex = ref["exec"]
    b7 = ref["b7_proof"]

    rows.append({
        "name": "`rustc -O3` (Idiomatic AoS / Vec)",
        "compile_small_ms": b1s["rustc_o3_ms"],
        "compile_med_ms": b1m["rustc_o3_ms"],
        "compile_inc_ms": None,
        "b2_physics_us": ex["b2_physics"]["rust_aos_us"],
        "b3_crc4k_us": ex["b3_checksum"]["rust_sw_4k_us"],
        "b3_crc4m_us": ex["b3_checksum"]["rust_sw_4m_us"],
        "b4_arena4k_us": ex["b4_arena_4k"]["rust_alloc_us"],
        "b5_raytrace_us": ex["b5_raytrace"]["rust_aos_us"],
        "b6_exprc_us": ex["b6_exprc"]["rust_us"],
        "b7_proof_ms": None,
    })
    rows.append({
        "name": "`rustc -O0` (Debug Baseline)",
        "compile_small_ms": b1s["rustc_o0_ms"],
        "compile_med_ms": b1m["rustc_o0_ms"],
        "compile_inc_ms": None,
        "b2_physics_us": None, "b3_crc4k_us": None, "b3_crc4m_us": None,
        "b4_arena4k_us": None, "b5_raytrace_us": None, "b6_exprc_us": None, "b7_proof_ms": None,
    })
    rows.append({
        "name": "`gcc -O3 -march=native` (AoS / malloc)",
        "compile_small_ms": b1s["gcc_o3_ms"],
        "compile_med_ms": b1m["gcc_o3_ms"],
        "compile_inc_ms": None,
        "b2_physics_us": ex["b2_physics"]["c_aos_us"],
        "b3_crc4k_us": ex["b3_checksum"]["c_hw_4k_us"],
        "b3_crc4m_us": ex["b3_checksum"]["c_hw_4m_us"],
        "b4_arena4k_us": ex["b4_arena_4k"]["c_malloc_us"],
        "b5_raytrace_us": ex["b5_raytrace"]["c_aos_us"],
        "b6_exprc_us": ex["b6_exprc"]["c_us"],
        "b7_proof_ms": None,
    })
    rows.append({
        "name": "`gcc -O3 -march=native` (Hand-SoA / Arena Ceiling)",
        "compile_small_ms": None, "compile_med_ms": None, "compile_inc_ms": None,
        "b2_physics_us": ex["b2_physics"]["c_soa_us"],
        "b3_crc4k_us": ex["b3_checksum"]["libdeflate_4k_us"] if ex["b3_checksum"]["libdeflate_4k_us"] > 0 else None,
        "b3_crc4m_us": ex["b3_checksum"]["libdeflate_4m_us"] if ex["b3_checksum"]["libdeflate_4m_us"] > 0 else None,
        "b4_arena4k_us": ex["b4_arena_4k"]["c_arena_us"],
        "b5_raytrace_us": ex["b5_raytrace"]["c_soa_us"],
        "b6_exprc_us": None,
        "b7_proof_ms": None,
    })
    rows.append({
        "name": "`Lean 4.29` (1:1 Exported 1K Theorems)",
        "compile_small_ms": None, "compile_med_ms": None, "compile_inc_ms": None,
        "b2_physics_us": None, "b3_crc4k_us": None, "b3_crc4m_us": None,
        "b4_arena4k_us": None, "b5_raytrace_us": None, "b6_exprc_us": None,
        "b7_proof_ms": b7["lean4_wall_ms"],
    })
    rows.append({
        "name": "`Anthropic Rattle` (Published Target Anchor)",
        "compile_small_ms": round(b1s["rustc_o0_ms"] / 10.0, 2),
        "compile_med_ms": round(b1m["rustc_o0_ms"] / 10.0, 2),
        "compile_inc_ms": 100.0,
        "b2_physics_us": None, "b3_crc4k_us": None, "b3_crc4m_us": None,
        "b4_arena4k_us": None, "b5_raytrace_us": None, "b6_exprc_us": None, "b7_proof_ms": None,
    })
    return rows


def render_table(rows):
    col_ranks = {}
    for key, _, direction, _ in COLUMNS:
        vals = [r.get(key) for r in rows]
        col_ranks[key] = rank_column(vals, direction)

    header = "| System / Compiler Version | " + " | ".join(h for _, h, _, _ in COLUMNS) + " |"
    sep = "| :--- | " + " | ".join("---:" for _ in COLUMNS) + " |"
    lines = [header, sep]
    for idx, r in enumerate(rows):
        cells = [r["name"]]
        for key, _, _, fmt in COLUMNS:
            v = r.get(key)
            if v is None:
                cells.append("—")
            else:
                medal = MEDALS.get(col_ranks[key].get(idx, 99), "")
                cells.append(f"{medal}`{fmt.format(v)}`")
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines)


def verify_table(md: str):
    lines = [l for l in md.splitlines() if l.strip()]
    header_rows = [i for i, l in enumerate(lines) if l.startswith("| :---")]
    if len(header_rows) != 1:
        raise SystemExit(f"FAIL: expected exactly 1 unified table, found {len(header_rows)}")
    data_lines = lines[2:]
    num_cols = len(COLUMNS)
    for col_idx in range(num_cols):
        cells = [l.split("|")[col_idx + 2].strip() for l in data_lines]
        non_empty = [c for c in cells if c != "—"]
        if non_empty and not any("🏅" in c for c in non_empty):
            raise SystemExit(f"FAIL: column {COLUMNS[col_idx][1]} missing 🏅 medal!")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--inputs", nargs="+", required=True, help="Label=path.json pairs")
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    receipts = []
    for item in args.inputs:
        label, path = item.split("=", 1)
        receipts.append((label, json.loads(pathlib.Path(path).read_text())))

    rows = build_rows_from_receipts(receipts)
    md = render_table(rows)
    if args.verify:
        verify_table(md)
    if args.out:
        pathlib.Path(args.out).write_text(md + "\n")
    print(md)


if __name__ == "__main__":
    main()
