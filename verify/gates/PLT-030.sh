#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-030]: Wave-26 Rule-of-Two check_alloc, verify_emitted_{elf64,macho_arm64} & TestConeSpec
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"

cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml"
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml"
echo "[PLT-030] PASS: Rule-of-Two check_alloc, verify_emitted_{elf64,macho_arm64} (A64 x18 decoder) & 8-field TestConeSpec verified!"
