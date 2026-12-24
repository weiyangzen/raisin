#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Raisin v0.7.1 — 20 Adversarial Negative Soundness Torture Tests (T01..T20)
#                 + Bonus Soundness & Positive Corner-Case Tests (`raisin-lean`)
set -euo pipefail

BIN="${1:-/tmp/raisin-lean}"
if [ ! -x "$BIN" ]; then
  echo "FAIL: binary not executable: $BIN" >&2
  exit 1
fi

TMPDIR_T="$(mktemp -d /tmp/raisin_lean_t20.XXXXXX)"
trap 'rm -rf "$TMPDIR_T"' EXIT

PASS=0
FAIL=0

# Common minimal valid prelude (strict topological DAG order): False, True, Bool, Nat, Eq
write_prelude() {
  cat <<'EOF'
0.1.0
1 #NS 0 False
2 #NS 1 rec
3 #NS 0 True
4 #NS 3 intro
5 #NS 3 rec
6 #NS 0 Nat
7 #NS 6 zero
8 #NS 6 succ
9 #NS 6 rec
10 #NS 0 Bool
11 #NS 10 false
12 #NS 10 true
13 #NS 10 rec
14 #NS 0 Eq
15 #NS 14 refl
16 #NS 14 rec
17 #NS 0 u
18 #NS 0 v
19 #NS 0 x
20 #NS 0 y
21 #NS 0 a
22 #NS 0 b
23 #NS 0 motive
24 #NS 0 h
1 #US 0
2 #US 1
3 #UP 17
4 #UP 18
0 #ES 0
1 #ES 1
2 #ES 2
3 #ES 3
4 #ES 4
5 #EV 0
6 #EV 1
7 #EV 2
8 #EV 3
9 #EV 4
10 #EC 1
11 #EC 3
12 #EC 4
13 #EC 6
14 #EC 7
15 #EC 8
16 #EC 10
17 #EC 11
18 #EC 12
19 #EC 14 3
20 #EC 15 3
21 #EP #BD 19 13 13
#IND_BEGIN 1 0 1
#IND 1 0 0 0 0 0 0 1 1 0
23 #EP #BD 19 10 3
26 #EA 6 5
25 #EP #BD 19 10 26
24 #EP #BD 23 23 25
#REC 2 24 0 0 1 0 0 1 1 0 17
#IND_END
#IND_BEGIN 1 1 1
#IND 3 0 0 0 0 0 0 1 3 1 4
#CTOR 4 11 3 0 0 0
27 #EP #BD 19 11 3
28 #EA 5 12
29 #EA 7 5
30 #EP #BD 19 11 29
31 #EP #BD 24 28 30
32 #EP #BD 23 27 31
34 #EL #BD 24 28 5
33 #EL #BD 23 27 34
#REC 5 32 0 0 1 1 1 1 3 1 4 0 33 17
#IND_END
#IND_BEGIN 1 2 1
#IND 10 1 0 0 0 0 0 1 10 2 11 12
#CTOR 11 16 10 0 0 0
#CTOR 12 16 10 1 0 0
35 #EP #BD 19 16 3
36 #EA 5 17
37 #EA 6 18
38 #EA 8 5
39 #EP #BD 19 16 38
40 #EP #BD 24 37 39
41 #EP #BD 24 36 40
42 #EP #BD 23 35 41
45 #EL #BD 24 37 6
44 #EL #BD 24 36 45
43 #EL #BD 23 35 44
48 #EL #BD 24 37 5
47 #EL #BD 24 36 48
46 #EL #BD 23 35 47
#REC 13 42 0 0 1 2 0 1 10 2 11 0 43 12 0 46 17
#IND_END
#IND_BEGIN 1 2 1
#IND 6 1 0 0 1 0 0 1 6 2 7 8
#CTOR 7 13 6 0 0 0
#CTOR 8 21 6 1 0 1
49 #EP #BD 19 13 3
50 #EA 5 14
51 #EA 15 6
52 #EA 8 51
53 #EA 7 5
54 #EP #BD 24 53 52
55 #EP #BD 19 13 54
56 #EA 8 5
57 #EP #BD 19 13 56
58 #EP #BD 24 55 57
59 #EP #BD 24 50 58
60 #EP #BD 23 49 59
63 #EL #BD 24 55 6
62 #EL #BD 24 50 63
61 #EL #BD 23 49 62
64 #EC 9 3
65 #EA 64 8
66 #EA 65 7
67 #EA 66 6
68 #EA 67 5
69 #EA 6 5
70 #EA 69 68
71 #EL #BD 19 13 70
72 #EL #BD 24 55 71
73 #EL #BD 24 50 72
74 #EL #BD 23 49 73
#REC 9 60 0 0 1 2 0 1 6 2 7 0 61 8 1 74 17
#IND_END
#IND_BEGIN 1 1 1
75 #EP #BD 22 6 0
76 #EP #BD 21 5 75
77 #EP #BD 19 3 76
#IND 14 77 2 1 0 0 0 1 14 1 15 17
78 #EA 19 6
79 #EA 78 5
80 #EA 79 5
81 #EP #BD 21 5 80
82 #EP #BD 19 3 81
#CTOR 15 82 14 0 2 0 17
83 #EA 19 7
84 #EA 83 6
85 #EA 84 5
86 #EP #BD 24 85 4
87 #EP #BD 22 6 86
88 #EA 20 7
89 #EA 88 6
90 #EA 5 6
91 #EA 90 89
92 #EA 19 9
93 #EA 92 8
94 #EA 93 5
95 #EA 8 6
96 #EA 95 5
97 #EP #BD 24 94 96
98 #EP #BD 22 8 97
99 #EP #BD 24 91 98
100 #EP #BD 23 87 99
101 #EP #BD 21 5 100
102 #EP #BD 19 3 101
103 #EL #BD 24 91 5
104 #EL #BD 23 87 103
105 #EL #BD 21 5 104
106 #EL #BD 19 3 105
#REC 16 102 2 1 1 1 1 1 14 1 15 0 106 18 17
#IND_END
EOF
}

expect_reject() {
  local tid="$1"
  local expected_err="$2"
  local file="$3"
  local extra="${4:-}"
  set +e
  local out
  out="$("$BIN" "$file" $extra 2>&1)"
  local rc=$?
  set -e
  if [ "$rc" -ne 0 ] && [[ "$out" == *"$expected_err"* ]]; then
    echo "PASS [$tid] rejected rc=$rc ($out)"
    PASS=$((PASS + 1))
  else
    echo "FAIL [$tid] expected non-zero + $expected_err, got rc=$rc ($out)" >&2
    FAIL=$((FAIL + 1))
  fi
}

expect_accept() {
  local tid="$1"
  local file="$2"
  local extra="${3:-}"
  set +e
  local out
  out="$("$BIN" "$file" $extra 2>&1)"
  local rc=$?
  set -e
  if [ "$rc" -eq 0 ] && [[ "$out" == *"RAISIN_LEAN_OK"* ]]; then
    echo "PASS [$tid] accepted ($out)"
    PASS=$((PASS + 1))
  else
    echo "FAIL [$tid] expected accept rc=0, got rc=$rc ($out)" >&2
    FAIL=$((FAIL + 1))
  fi
}

# P00: Prelude itself MUST pass under --strict-axioms!
write_prelude > "$TMPDIR_T/p00.export"
expect_accept "P00_prelude" "$TMPDIR_T/p00.export" "--strict-axioms"

# T01: Wrong type in #DEF (Nat := Bool.true) -> ERR_TYPE_MISMATCH
{ write_prelude; cat <<'EOF'
50 #NS 0 bad_def
#DEF 50 13 18 A
EOF
} > "$TMPDIR_T/t01.export"
expect_reject "T01_type_mismatch" "ERR_TYPE_MISMATCH" "$TMPDIR_T/t01.export" "--strict-axioms"

# T02: Non-Prop #THM (#THM bad_thm : Nat := Nat.zero) -> ERR_THM_NOT_PROP
{ write_prelude; cat <<'EOF'
50 #NS 0 bad_thm
#THM 50 13 14
EOF
} > "$TMPDIR_T/t02.export"
expect_reject "T02_thm_not_prop" "ERR_THM_NOT_PROP" "$TMPDIR_T/t02.export" "--strict-axioms"

# T03: Loose BVar in top-level decl -> ERR_LOOSE_BVAR
{ write_prelude; cat <<'EOF'
50 #NS 0 loose_ax
#AX 50 5
EOF
} > "$TMPDIR_T/t03.export"
expect_reject "T03_loose_bvar" "ERR_LOOSE_BVAR" "$TMPDIR_T/t03.export"

# T04: Undeclared universe param `u` in #DEF (empty levelParams!) -> ERR_LEVEL_PARAM
{ write_prelude; cat <<'EOF'
50 #NS 0 bad_up
#DEF 50 4 3 A
EOF
} > "$TMPDIR_T/t04.export"
expect_reject "T04_undeclared_uparam" "ERR_LEVEL_PARAM" "$TMPDIR_T/t04.export"

# T05: Unapproved custom axiom `cheat : False` under --strict-axioms -> ERR_STRICT_AXIOM
{ write_prelude; cat <<'EOF'
50 #NS 0 cheat
#AX 50 10
EOF
} > "$TMPDIR_T/t05.export"
expect_reject "T05_custom_axiom_strict" "ERR_STRICT_AXIOM" "$TMPDIR_T/t05.export" "--strict-axioms"

# T06: Spoofed `propext : False` under --strict-axioms -> ERR_STRICT_AXIOM
{ write_prelude; cat <<'EOF'
50 #NS 0 propext
#AX 50 10
EOF
} > "$TMPDIR_T/t06.export"
expect_reject "T06_spoof_propext" "ERR_STRICT_AXIOM" "$TMPDIR_T/t06.export" "--strict-axioms"

# T07: Spoofed `Nat.add _ _ := 0` trying to prove `Nat.add 2 2 = 4` by Eq.refl -> ERR_TYPE_MISMATCH
{ write_prelude; cat <<'EOF'
50 #NS 6 add
51 #NS 0 boom
200 #ELN 0
201 #ELN 2
202 #ELN 4
203 #EP #BD 19 13 21
205 #EL #BD 20 13 200
204 #EL #BD 19 13 205
#DEF 50 203 204 R 1
206 #EC 50
207 #EA 206 201
208 #EA 207 201
209 #EC 14 1
210 #EA 209 13
211 #EA 210 208
212 #EA 211 202
213 #EC 15 1
214 #EA 213 13
215 #EA 214 202
#THM 51 212 215
EOF
} > "$TMPDIR_T/t07.export"
expect_reject "T07_spoof_nat_add" "ERR_TYPE_MISMATCH" "$TMPDIR_T/t07.export" "--strict-axioms"

# T08: Unsealed/rogue #CTOR outside #IND_BEGIN..#IND_END injecting ctor into False -> ERR_IND_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 1 fake_intro
#CTOR 50 10 1 0 0 0
EOF
} > "$TMPDIR_T/t08.export"
expect_reject "T08_rogue_ctor_unsealed" "ERR_IND_INVALID" "$TMPDIR_T/t08.export"

# T09: Unclosed #IND_BEGIN without #IND_END -> ERR_IND_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 MyEmpty
#IND_BEGIN 1 0 0
#IND 50 1 0 0 0 0 0 1 50 0
EOF
} > "$TMPDIR_T/t09.export"
expect_reject "T09_unclosed_ind_block" "ERR_IND_INVALID" "$TMPDIR_T/t09.export"

# T10: Large elimination from Prop inductive with non-Prop witness (`ExistsNat : Prop | intro : Nat -> ExistsNat`) -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 ExistsNat
51 #NS 50 intro
52 #NS 50 rec
200 #EC 50
201 #EP #BD 19 13 200
#IND_BEGIN 1 1 1
#IND 50 0 0 0 0 0 0 1 50 1 51
#CTOR 51 201 50 0 0 1
202 #EP #BD 24 200 3
203 #EC 51
204 #EA 203 5
205 #EA 6 204
206 #EP #BD 19 13 205
207 #EA 7 5
208 #EP #BD 24 200 207
209 #EP #BD 24 206 208
210 #EP #BD 23 202 209
211 #EA 6 5
212 #EL #BD 19 13 211
213 #EL #BD 24 206 212
214 #EL #BD 23 202 213
#REC 52 210 0 0 1 1 0 1 50 1 51 1 214 17
#IND_END
EOF
} > "$TMPDIR_T/t10.export"
expect_reject "T10_prop_large_elim" "ERR_REC_INVALID" "$TMPDIR_T/t10.export"

# T11: Indirect dependent Prop-projection leak (`PropSigma : Prop | mk (x : Nat) (h : Eq Nat x x) : PropSigma`; projecting field 1!) -> ERR_PROJ_PROP_LEAK
{ write_prelude; cat <<'EOF'
50 #NS 0 PropSigma
51 #NS 50 mk
52 #NS 0 leak_fn
200 #EC 50
201 #EC 14 1
202 #EA 201 13
203 #EA 202 5
204 #EA 203 5
205 #EP #BD 24 204 200
206 #EP #BD 19 13 205
#IND_BEGIN 1 1 0
#IND 50 0 0 0 0 0 0 1 50 1 51
#CTOR 51 206 50 0 0 2
#IND_END
207 #EJ 50 1 5
208 #EL #BD 24 200 207
209 #EJ 50 0 5
210 #EA 202 209
211 #EA 210 209
212 #EP #BD 24 200 211
#DEF 52 212 208 A
EOF
} > "$TMPDIR_T/t11.export"
expect_reject "T11_indirect_proj_prop_leak" "ERR_PROJ_PROP_LEAK" "$TMPDIR_T/t11.export"

# T12: Universe impredicativity leak (`Box : Type 0 | mk : Type 0 -> Box`, field in Sort 2 inside Sort 1!) -> ERR_IND_UNIVERSE
{ write_prelude; cat <<'EOF'
50 #NS 0 BadBox
51 #NS 50 mk
200 #EC 50
201 #EP #BD 19 1 200
#IND_BEGIN 1 1 0
#IND 50 1 0 0 0 0 0 1 50 1 51
#CTOR 51 201 50 0 0 1
#IND_END
EOF
} > "$TMPDIR_T/t12.export"
expect_reject "T12_ind_universe_leak" "ERR_IND_UNIVERSE" "$TMPDIR_T/t12.export"

# T13: Negative recursion (`Bad : Type 0 | mk : (Bad -> False) -> Bad`) -> ERR_IND_POSITIVITY
{ write_prelude; cat <<'EOF'
50 #NS 0 BadNeg
51 #NS 50 mk
200 #EC 50
201 #EP #BD 19 200 10
202 #EP #BD 24 201 200
#IND_BEGIN 1 1 0
#IND 50 1 0 0 1 0 0 1 50 1 51
#CTOR 51 202 50 0 0 1
#IND_END
EOF
} > "$TMPDIR_T/t13.export"
expect_reject "T13_negative_positivity" "ERR_IND_POSITIVITY" "$TMPDIR_T/t13.export"

# T14: Invalid K-recursor flag (`k=1` on BadK, which is Type with 2 ctors!) -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 BadK
51 #NS 50 c0
52 #NS 50 c1
53 #NS 50 rec
200 #EC 50
201 #EC 51
202 #EC 52
203 #EP #BD 19 200 3
204 #EA 5 201
205 #EA 6 202
206 #EA 8 5
207 #EP #BD 19 200 206
208 #EP #BD 24 205 207
209 #EP #BD 24 204 208
210 #EP #BD 23 203 209
213 #EL #BD 24 205 6
212 #EL #BD 24 204 213
211 #EL #BD 23 203 212
216 #EL #BD 24 205 5
215 #EL #BD 24 204 216
214 #EL #BD 23 203 215
#IND_BEGIN 1 2 1
#IND 50 1 0 0 0 0 0 1 50 2 51 52
#CTOR 51 200 50 0 0 0
#CTOR 52 200 50 1 0 0
#REC 53 210 0 0 1 2 1 1 50 2 51 0 211 52 0 214 17
#IND_END
EOF
} > "$TMPDIR_T/t14.export"
expect_reject "T14_invalid_k_flag" "ERR_REC_INVALID" "$TMPDIR_T/t14.export"

# T15: Forged #REC rule rhs (SwappedRec whose rule for c0 returns minor for c1!) -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 SwappedRec
51 #NS 50 c0
52 #NS 50 c1
53 #NS 50 rec
200 #EC 50
201 #EC 51
202 #EC 52
203 #EP #BD 19 200 3
204 #EA 5 201
205 #EA 6 202
206 #EA 8 5
207 #EP #BD 19 200 206
208 #EP #BD 24 205 207
209 #EP #BD 24 204 208
210 #EP #BD 23 203 209
213 #EL #BD 24 205 5
212 #EL #BD 24 204 213
211 #EL #BD 23 203 212
#IND_BEGIN 1 2 1
#IND 50 1 0 0 0 0 0 1 50 2 51 52
#CTOR 51 200 50 0 0 0
#CTOR 52 200 50 1 0 0
#REC 53 210 0 0 1 2 0 1 50 2 51 0 211 52 0 211 17
#IND_END
EOF
} > "$TMPDIR_T/t15.export"
expect_reject "T15_forged_rec_rhs" "ERR_REC_INVALID" "$TMPDIR_T/t15.export"

# T16: Unfolding #OPQ MUST be forbidden (`#OPQ secret : Nat := 0`, `#THM leak : Eq Nat secret 0 := Eq.refl 0`) -> ERR_TYPE_MISMATCH
{ write_prelude; cat <<'EOF'
50 #NS 0 secret
51 #NS 0 leak
200 #ELN 0
#OPQ 50 13 200
201 #EC 50
202 #EC 14 1
203 #EA 202 13
204 #EA 203 201
205 #EA 204 200
206 #EC 15 1
207 #EA 206 13
208 #EA 207 200
#THM 51 205 208
EOF
} > "$TMPDIR_T/t16.export"
expect_reject "T16_opaque_unfold_blocked" "ERR_TYPE_MISMATCH" "$TMPDIR_T/t16.export"

# T17: Forged #QUOT primitive (`Quot.ind` with non-Prop codomain / wrong AST) -> ERR_QUOT_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 Quot
51 #NS 50 mk
52 #NS 50 ind
200 #EP #BD 22 6 0
201 #EP #BD 21 5 200
202 #EP #BD 24 201 3
203 #EP #BD 19 3 202
#QUOT 50 203 0 17
204 #EC 50 3
205 #EA 204 7
206 #EA 205 6
207 #EP #BD 21 6 206
208 #EP #BD 24 201 207
209 #EP #BD 19 3 208
#QUOT 51 209 1 17
#QUOT 52 10 3 17
EOF
} > "$TMPDIR_T/t17.export"
expect_reject "T17_forged_quot_ind" "ERR_QUOT_INVALID" "$TMPDIR_T/t17.export"

# T18: Proof irrelevance across DIFFERENT Props (`a : True`, `b : False` MUST NOT equate!) -> ERR_TYPE_MISMATCH
{ write_prelude; cat <<'EOF'
50 #NS 0 pi_attack
202 #EC 14 1
203 #EA 202 11
204 #EA 203 6
205 #EA 204 5
207 #EP #BD 22 10 205
206 #EP #BD 21 11 207
208 #EC 15 1
209 #EA 208 11
210 #EA 209 6
212 #EL #BD 22 10 210
211 #EL #BD 21 11 212
#THM 50 206 211
EOF
} > "$TMPDIR_T/t18.export"
expect_reject "T18_proof_irrel_diff_props" "ERR_TYPE_MISMATCH" "$TMPDIR_T/t18.export"

# T19: Malformed UTF-8 surrogate (`ed a0 80`) in #ELS -> ERR_UTF8_INVALID
{ write_prelude; cat <<'EOF'
200 #ELS ed a0 80
EOF
} > "$TMPDIR_T/t19.export"
expect_reject "T19_invalid_utf8_surrogate" "ERR_UTF8_INVALID" "$TMPDIR_T/t19.export"

# T20: NatLit before canonical Nat declared -> ERR_LIT_NO_CANON
cat <<'EOF' > "$TMPDIR_T/t20.export"
0.1.0
1 #NS 0 bad_lit
0 #ES 0
1 #ELN 42
#DEF 1 0 1 A
EOF
expect_reject "T20_natlit_before_canon_nat" "ERR_LIT_NO_CANON" "$TMPDIR_T/t20.export"

# T13b Bonus: Nested negative recursion (`Neg α := (α -> False)` then `BadNest | mk : Neg BadNest -> BadNest`) -> ERR_IND_POSITIVITY
{ write_prelude; cat <<'EOF'
50 #NS 0 Neg
51 #NS 50 mk
52 #NS 0 BadNest
53 #NS 52 mk
200 #EP #BD 19 1 1
201 #EC 50
202 #EA 201 6
203 #EP #BD 24 5 10
204 #EP #BD 24 203 202
205 #EP #BD 19 1 204
#IND_BEGIN 1 1 0
#IND 50 200 1 0 0 0 0 1 50 1 51
#CTOR 51 205 50 0 1 1
#IND_END
206 #EC 52
207 #EA 201 206
208 #EP #BD 24 207 206
#IND_BEGIN 1 1 0
#IND 52 1 0 0 1 1 0 1 52 1 53
#CTOR 53 208 52 0 0 1
#IND_END
EOF
} > "$TMPDIR_T/t13b.export"
expect_reject "T13b_nested_negative_positivity" "ERR_IND_POSITIVITY" "$TMPDIR_T/t13b.export"

# T19b Bonus: Forward DAG Expr reference -> ERR_PARSE
cat <<'EOF' > "$TMPDIR_T/t19b.export"
0.1.0
0 #EA 1 1
1 #ES 0
EOF
expect_reject "T19b_forward_dag_ref" "ERR_PARSE" "$TMPDIR_T/t19b.export"

# T20b Bonus: Duplicate declaration redefinition -> ERR_DUPLICATE_DECL
{ write_prelude; cat <<'EOF'
50 #NS 0 dup
200 #ELN 1
#DEF 50 13 200 A
#DEF 50 13 200 A
EOF
} > "$TMPDIR_T/t20b.export"
expect_reject "T20b_duplicate_decl" "ERR_DUPLICATE_DECL" "$TMPDIR_T/t20b.export"

# P01 Bonus: Positive K-recursor reduction on True.rec (0 indices!) + 2^256 (257-bit 5-limb BigNat!)
{ write_prelude; cat <<'EOF'
50 #NS 0 k_true_test
51 #NS 0 big_nat_256
200 #ELN 115792089237316195423570985008687907853269984665640564039457584007913129639936
#DEF 51 13 200 A
201 #EC 5 1
202 #EL #BD 19 11 13
203 #EA 201 202
204 #EA 203 200
205 #EA 204 5
206 #EC 14 1
207 #EA 206 13
208 #EA 207 205
209 #EA 208 200
210 #EP #BD 24 11 209
211 #EC 15 1
212 #EA 211 13
213 #EA 212 200
214 #EL #BD 24 11 213
#THM 50 210 214
EOF
} > "$TMPDIR_T/p01.export"
expect_accept "P01_k_true_and_257bit_nat" "$TMPDIR_T/p01.export" "--strict-axioms"

# T21 (Carbon P0-1): 0-rule forged #REC pwn : False -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 Dummy
51 #NS 50 mk
52 #NS 50 pwn
200 #EC 50
#IND_BEGIN 1 1 1
#IND 50 0 0 0 0 0 0 1 50 1 51
#CTOR 51 200 50 0 0 0
#REC 52 10 0 0 0 0 0 1 50 0
#IND_END
EOF
} > "$TMPDIR_T/t21.export"
expect_reject "T21_p01_zero_rule_rec_false" "ERR_REC_INVALID" "$TMPDIR_T/t21.export" "--strict-axioms"

# T22 (Carbon P0-2): Spoofed Nat.xor (returning 5 on b=3, 0 else) rejected by 256-bit SHA-256 Merkle pin -> ERR_TYPE_MISMATCH
{ write_prelude; cat <<'EOF'
50 #NS 6 xor
51 #NS 0 boom
200 #ELN 0
201 #ELN 1
202 #EP #BD 19 13 21
203 #EL #BD 20 13 200
204 #EL #BD 19 13 203
#DEF 50 202 204 R 1
205 #EC 50
206 #EA 205 201
207 #EA 206 200
208 #EC 14 1
209 #EA 208 13
210 #EA 209 207
211 #EA 210 201
212 #EC 15 1
213 #EA 212 13
214 #EA 213 201
#THM 51 211 214
EOF
} > "$TMPDIR_T/t22.export"
expect_reject "T22_p02_spoof_nat_xor_merkle" "ERR_TYPE_MISMATCH" "$TMPDIR_T/t22.export" "--strict-axioms"

# T23 (Carbon P0-3): Uninhabited `inductive String | mk : False -> String` + `#ELS` -> ERR_LIT_NO_CANON
{ write_prelude; cat <<'EOF'
50 #NS 0 String
51 #NS 50 mk
52 #NS 0 boom
200 #EC 50
201 #EP #BD 24 10 200
#IND_BEGIN 1 1 0
#IND 50 1 0 0 0 0 0 1 50 1 51
#CTOR 51 201 50 0 0 1
#IND_END
202 #ELS
203 #EJ 50 0 202
#THM 52 10 203
EOF
} > "$TMPDIR_T/t23.export"
expect_reject "T23_p03_uninhabited_string_strlit" "ERR_LIT_NO_CANON" "$TMPDIR_T/t23.export" "--strict-axioms"

# T24 (Carbon P0-4a): Constructor return-type universe spoofing (`BadUniv.{u} : Sort (u+2) | mk : Sort (u+1) -> BadUniv.{0}`) -> ERR_IND_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 BadUniv
51 #NS 50 mk
5 #US 3
6 #US 5
200 #ES 5
201 #ES 6
202 #EC 50 0
203 #EP #BD 19 200 202
#IND_BEGIN 1 1 0
#IND 50 201 0 0 0 0 0 1 50 1 51 17
#CTOR 51 203 50 0 0 1 17
#IND_END
EOF
} > "$TMPDIR_T/t24.export"
expect_reject "T24_p04a_ctor_ret_univ_spoof" "ERR_IND_INVALID" "$TMPDIR_T/t24.export" "--strict-axioms"

# T25 (Carbon P0-4b): Return-index block-inductive Russell paradox (`B.mk : B A`) -> ERR_IND_POSITIVITY
{ write_prelude; cat <<'EOF'
50 #NS 0 RussA
51 #NS 0 RussB
52 #NS 50 mk
53 #NS 51 mk
200 #EP #BD 19 0 0
201 #EC 50
202 #EC 51
203 #EA 202 201
#IND_BEGIN 2 2 0
#IND 50 0 0 0 1 0 0 2 50 51 1 52
#IND 51 200 0 1 1 0 0 2 50 51 1 53
#CTOR 52 201 50 0 0 0
#CTOR 53 203 51 0 0 0
#IND_END
EOF
} > "$TMPDIR_T/t25.export"
expect_reject "T25_p04b_ctor_ret_index_russell" "ERR_IND_POSITIVITY" "$TMPDIR_T/t25.export" "--strict-axioms"

# T26 (Carbon P0-4c): Nested Eq Russell paradox (`inductive Russell : Prop | mk : Eq.{1} Prop Russell False -> Russell`) -> ERR_IND_POSITIVITY
{ write_prelude; cat <<'EOF'
50 #NS 0 Russell
51 #NS 50 mk
200 #EC 50
201 #EC 14 1
202 #EA 201 0
203 #EA 202 200
204 #EA 203 10
205 #EP #BD 24 204 200
#IND_BEGIN 1 1 0
#IND 50 0 0 0 1 1 0 1 50 1 51
#CTOR 51 205 50 0 0 1
#IND_END
EOF
} > "$TMPDIR_T/t26.export"
expect_reject "T26_p04c_nested_eq_russell" "ERR_IND_POSITIVITY" "$TMPDIR_T/t26.export" "--strict-axioms"

# T27 (Carbon P0-5): Mutual Prop inductive large-elim leak (`MutA | mk : MutB -> MutA`, `MutB | c0 | c1`, `MutA.rec.{u}`!) -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 MutA
51 #NS 0 MutB
52 #NS 50 mk
53 #NS 51 c0
54 #NS 51 c1
55 #NS 50 rec
200 #EC 50
201 #EC 51
202 #EP #BD 19 201 200
203 #EP #BD 19 200 3
204 #EP #BD 19 201 3
205 #EC 52
206 #EC 53
207 #EC 54
208 #EA 205 6
209 #EA 8 208
210 #EA 6 5
211 #EP #BD 24 210 209
212 #EP #BD 19 201 211
213 #EA 6 206
214 #EA 7 207
222 #EV 5
215 #EA 222 5
216 #EP #BD 19 200 215
217 #EP #BD 24 214 216
218 #EP #BD 24 213 217
219 #EP #BD 24 212 218
220 #EP #BD 23 204 219
221 #EP #BD 23 203 220
#IND_BEGIN 2 3 1
#IND 50 0 0 0 1 0 0 2 50 51 1 52
#IND 51 0 0 0 1 0 0 2 50 51 2 53 54
#CTOR 52 202 50 0 0 1
#CTOR 53 201 51 0 0 0
#CTOR 54 201 51 1 0 0
#REC 55 221 0 0 2 3 0 2 50 51 0 17
#IND_END
EOF
} > "$TMPDIR_T/t27.export"
expect_reject "T27_p05_mutual_prop_large_elim" "ERR_REC_INVALID" "$TMPDIR_T/t27.export" "--strict-axioms"

# T28 (Carbon P0-6): `#IND.ctors` list spoofing (`n_ctor=0` pointing to foreign `True.intro`) -> ERR_IND_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 FakeStruct
#IND_BEGIN 1 0 0
#IND 50 1 0 0 0 0 0 1 50 1 4
#IND_END
EOF
} > "$TMPDIR_T/t28.export"
expect_reject "T28_p06_ctors_list_spoof" "ERR_IND_INVALID" "$TMPDIR_T/t28.export" "--strict-axioms"

# T28b (Carbon P1-2): `#EV 4294967295` u32 wrapping lbr -> 0 -> ERR_PARSE
{ write_prelude; cat <<'EOF'
200 #EV 4294967295
EOF
} > "$TMPDIR_T/t28b.export"
expect_reject "T28b_p12_bvar_u32_wrap" "ERR_PARSE" "$TMPDIR_T/t28b.export"

# T28c (Carbon P1-1): Unsealed `#CTOR` referencing block `#CTOR` / `Proj(block_ind)` -> ERR_IND_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 SelfProj
51 #NS 50 mk
200 #EC 50
201 #EJ 50 0 5
202 #EP #BD 24 201 200
203 #EP #BD 19 200 202
#IND_BEGIN 1 1 0
#IND 50 1 0 0 0 0 0 1 50 1 51
#CTOR 51 203 50 0 0 2
#IND_END
EOF
} > "$TMPDIR_T/t28c.export"
expect_reject "T28c_p11_ctor_unsealed_proj" "ERR_IND_INVALID" "$TMPDIR_T/t28c.export"

# T29 (Carbon R2 P0-1): Forged nested `#REC` smuggling `Sort u` large elim for 2-ctor `Prop` container `TwoPropUnit N` -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 Wrap
51 #NS 50 mk
52 #NS 0 TwoPropUnit
53 #NS 52 c0
54 #NS 52 c1
55 #NS 0 N
56 #NS 55 mk
57 #NS 55 bad_rec
200 #EC 50
201 #EP #BD 19 1 1
202 #EA 200 6
203 #EP #BD 19 5 202
204 #EP #BD 19 1 203
#IND_BEGIN 1 1 0
#IND 50 201 1 0 0 0 0 1 50 1 51
#CTOR 51 204 50 0 1 1
#IND_END
205 #EC 52
206 #EP #BD 19 1 0
207 #EA 205 5
208 #EP #BD 19 1 207
#IND_BEGIN 1 2 0
#IND 52 206 1 0 0 0 0 1 52 2 53 54
#CTOR 53 208 52 0 1 0
#CTOR 54 208 52 1 1 0
#IND_END
209 #EC 55
210 #EA 200 209
211 #EP #BD 19 210 209
212 #EA 205 209
213 #EP #BD 19 209 3
214 #EP #BD 19 212 3
215 #EC 56
216 #EA 215 5
217 #EA 7 216
218 #EP #BD 19 210 217
219 #EC 53
220 #EC 54
221 #EA 219 209
222 #EA 220 209
223 #EA 6 221
224 #EA 7 222
225 #EA 9 5
226 #EP #BD 19 212 225
227 #EP #BD 24 224 226
228 #EP #BD 24 223 227
229 #EP #BD 24 218 228
230 #EP #BD 23 214 229
231 #EP #BD 23 213 230
232 #EL #BD 24 224 6
233 #EL #BD 24 223 232
234 #EL #BD 24 218 233
235 #EL #BD 23 214 234
236 #EL #BD 23 213 235
237 #EL #BD 24 224 5
238 #EL #BD 24 223 237
239 #EL #BD 24 218 238
240 #EL #BD 23 214 239
241 #EL #BD 23 213 240
#IND_BEGIN 1 1 1
#IND 55 1 0 0 1 1 0 1 55 1 56
#CTOR 56 211 55 0 0 1
#REC 57 231 0 0 2 3 0 1 55 2 53 0 236 54 0 241 17
#IND_END
EOF
} > "$TMPDIR_T/t29.export"
expect_reject "T29_r2_p01_nested_rec_prop_large_elim" "ERR_REC_INVALID" "$TMPDIR_T/t29.export" "--strict-axioms"

# T30 (Carbon R2 P0-2): First-decl `NegZero` (`did=0`, negative param 0) wrapped in `Wrap` + `Russell` -> ERR_IND_POSITIVITY
cat <<'EOF' > "$TMPDIR_T/t30.export"
0.1.0
1 #NS 0 NegZero
2 #NS 1 mk
3 #NS 0 False
4 #NS 0 Wrap
5 #NS 4 mk
6 #NS 0 Russell
7 #NS 6 mk
8 #NS 0 a
9 #NS 0 b
10 #NS 0 f
0 #ES 0
1 #EV 0
2 #EV 1
3 #EV 2
10 #EC 1
11 #EP #BD 9 0 0
12 #EP #BD 8 0 11
13 #EA 10 3
14 #EA 13 2
15 #EP #BD 10 2 2
16 #EP #BD 10 15 14
17 #EP #BD 9 0 16
18 #EP #BD 8 0 17
#IND_BEGIN 1 1 0
#IND 1 12 2 0 0 0 0 1 1 1 2
#CTOR 2 18 1 0 2 1
#IND_END
19 #EC 3
#IND_BEGIN 1 0 0
#IND 3 0 0 0 0 0 0 1 3 0
#IND_END
20 #EC 4
21 #EA 10 1
22 #EA 21 19
23 #EA 20 2
24 #EP #BD 10 22 23
25 #EP #BD 8 0 24
#IND_BEGIN 1 1 0
#IND 4 11 1 0 0 0 0 1 4 1 5
#CTOR 5 25 4 0 1 1
#IND_END
26 #EC 6
27 #EA 20 26
28 #EP #BD 10 27 26
#IND_BEGIN 1 1 0
#IND 6 0 0 0 1 1 0 1 6 1 7
#CTOR 7 28 6 0 0 1
#IND_END
EOF
expect_reject "T30_r2_p02_pos_vis_did0_zero_key" "ERR_IND_POSITIVITY" "$TMPDIR_T/t30.export" "--strict-axioms"

# T31 (Carbon R3 P0-1a): Universe-polymorphic `PolyBool.{u} : Sort u | f | t` smuggling `Sort v` large elim -> ERR_REC_INVALID
{ write_prelude; cat <<'EOF'
50 #NS 0 PolyBool
51 #NS 50 f
52 #NS 50 t
53 #NS 50 rec
54 #NS 0 pwn
200 #EC 50 3
201 #EC 51 3
202 #EC 52 3
203 #EP #BD 19 200 4
204 #EA 5 201
205 #EA 6 202
206 #EA 8 5
207 #EP #BD 19 200 206
208 #EP #BD 24 205 207
209 #EP #BD 24 204 208
210 #EP #BD 23 203 209
213 #EL #BD 24 205 6
212 #EL #BD 24 204 213
211 #EL #BD 23 203 212
216 #EL #BD 24 205 5
215 #EL #BD 24 204 216
214 #EL #BD 23 203 215
#IND_BEGIN 1 2 1
#IND 50 3 0 0 0 0 0 1 50 2 51 52 17
#CTOR 51 200 50 0 0 0 17
#CTOR 52 200 50 1 0 0 17
#REC 53 210 0 0 1 2 0 1 50 2 51 0 211 52 0 214 18 17
#IND_END
EOF
} > "$TMPDIR_T/t31.export"
expect_reject "T31_r3_p01a_poly_sort_u_large_elim" "ERR_REC_INVALID" "$TMPDIR_T/t31.export" "--strict-axioms"

# T32 (Carbon R3 P0-1b): Mutual inductive result-universe mismatch `MA.{u} : Sort (max 1 u)` + `MB.{u} : Sort u` -> ERR_IND_INVALID
{ write_prelude; cat <<'EOF'
5 #UM 1 3
50 #NS 0 MA
51 #NS 0 MB
52 #NS 50 mk
53 #NS 51 c0
54 #NS 51 c1
200 #ES 5
201 #EC 50 3
202 #EC 51 3
203 #EP #BD 19 202 201
#IND_BEGIN 2 3 0
#IND 50 200 0 0 1 0 0 2 50 51 1 52 17
#IND 51 3 0 0 1 0 0 2 50 51 2 53 54 17
#CTOR 52 203 50 0 0 1 17
#CTOR 53 202 51 0 0 0 17
#CTOR 54 202 51 1 0 0 17
#IND_END
EOF
} > "$TMPDIR_T/t32.export"
expect_reject "T32_r3_p01b_mutual_sort_mismatch" "ERR_IND_INVALID" "$TMPDIR_T/t32.export" "--strict-axioms"

echo "========================================="
echo "TORTURE SUITE SUMMARY: PASS=$PASS FAIL=$FAIL"
echo "========================================="
[ "$FAIL" -eq 0 ]
