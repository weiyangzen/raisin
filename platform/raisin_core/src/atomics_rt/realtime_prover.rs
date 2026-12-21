// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Static `@realtime` Zero-Alloc & Zero-Blocking Transitive Callgraph Prover (RSN-Z-004).
//! Statically rejects any `@realtime` function whose transitive callgraph touches dynamic
//! `ArenaInit`/`ArenaAlloc*` (`SYS_mmap`), blocking `OsOp` syscalls, `EffectKind::Io`, or
//! uncertified `extern "C"` functions, while allowing `StaticArena<N>` & lock-free atomics.

use crate::ast::EffectKind;
use crate::diag::{Diagnostic, Span};
use crate::mir::{MirFn, MirInst, MirModule, OsOp};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RealtimeViolationKind {
    DynamicArenaMmap { region_name: String },
    DynamicArenaAlloc { region_name: String },
    IoEffectForbidden,
    BlockingOsSyscall { op: OsOp },
    UncertifiedExternCall { callee: String },
    UnboundedRecursion { cycle_fn: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RealtimeViolation {
    pub root_fn: String,
    pub call_chain: Vec<String>,
    pub kind: RealtimeViolationKind,
    pub span: Span,
}

impl RealtimeViolation {
    pub fn to_diagnostic(&self) -> Diagnostic {
        let code = match &self.kind {
            RealtimeViolationKind::DynamicArenaMmap { .. }
            | RealtimeViolationKind::DynamicArenaAlloc { .. } => "E_REALTIME_ALLOC_VIOLATION",
            RealtimeViolationKind::BlockingOsSyscall { .. }
            | RealtimeViolationKind::IoEffectForbidden => "E_REALTIME_BLOCKING_SYSCALL",
            RealtimeViolationKind::UncertifiedExternCall { .. } => "E_REALTIME_UNCERTIFIED_EXTERN",
            RealtimeViolationKind::UnboundedRecursion { .. } => "E_REALTIME_RECURSION_FORBIDDEN",
        };
        let chain = self.call_chain.join(" -> ");
        Diagnostic::err(
            code,
            format!("@realtime violation along `{}`: {:?}", chain, self.kind),
            self.span,
        )
    }
}

#[derive(Debug, Clone)]
pub struct RealtimeProofReport {
    pub certified_roots: Vec<String>,
    pub reachable_checked: usize,
    pub max_call_depth: usize,
}

/// Returns true iff `op` can block or allocate kernel memory (forbidden in `@realtime` audio/IRQ threads).
pub fn is_blocking_os_op(op: OsOp) -> bool {
    matches!(
        op,
        OsOp::ReadFile
            | OsOp::WriteFile
            | OsOp::StdoutWrite
            | OsOp::StderrWrite
            | OsOp::Exit
            | OsOp::SleepMs
            | OsOp::StdinReadTimeout
            | OsOp::StdinRaw
            | OsOp::Syscall0
            | OsOp::Syscall1
            | OsOp::Syscall2
            | OsOp::Syscall3
            | OsOp::Syscall4
            | OsOp::Syscall5
            | OsOp::Syscall6
            | OsOp::MmapFd
            | OsOp::MunmapRaw
            | OsOp::MunmapSlice
    )
}

/// Proves that every function named in `realtime_roots` is transitively zero-alloc,
/// zero-blocking, non-recursive, and restricted to certified `@realtime_safe` externs.
pub fn prove_realtime_module(
    module: &MirModule,
    realtime_roots: &[&str],
    certified_externs: &BTreeSet<String>,
) -> Result<RealtimeProofReport, Vec<Diagnostic>> {
    let fn_map: BTreeMap<&str, &MirFn> = module
        .funcs
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();

    let mut violations = Vec::new();
    let mut visited_all = BTreeSet::new();
    let mut max_depth = 0usize;

    for &root in realtime_roots {
        if !fn_map.contains_key(root) {
            violations.push(Diagnostic::err(
                "E_REALTIME_UNKNOWN_ROOT",
                format!("@realtime root function '{}' not found in module", root),
                Span::default(),
            ));
            continue;
        }
        let mut stack = vec![root.to_string()];
        let mut active = BTreeSet::new();
        active.insert(root.to_string());
        let mut root_viols = Vec::new();

        dfs_check_realtime(
            root,
            root,
            &fn_map,
            certified_externs,
            &mut stack,
            &mut active,
            &mut visited_all,
            &mut max_depth,
            &mut root_viols,
        );
        for v in root_viols {
            violations.push(v.to_diagnostic());
        }
    }

    if !violations.is_empty() {
        return Err(violations);
    }
    Ok(RealtimeProofReport {
        certified_roots: realtime_roots.iter().map(|s| s.to_string()).collect(),
        reachable_checked: visited_all.len(),
        max_call_depth: max_depth,
    })
}

#[allow(clippy::too_many_arguments)]
fn dfs_check_realtime(
    root: &str,
    cur_name: &str,
    fn_map: &BTreeMap<&str, &MirFn>,
    certified_externs: &BTreeSet<String>,
    stack: &mut Vec<String>,
    active: &mut BTreeSet<String>,
    visited_all: &mut BTreeSet<String>,
    max_depth: &mut usize,
    out_viols: &mut Vec<RealtimeViolation>,
) {
    visited_all.insert(cur_name.to_string());
    if stack.len() > *max_depth {
        *max_depth = stack.len();
    }
    let Some(&func) = fn_map.get(cur_name) else { return };

    if func.effect == EffectKind::Io {
        out_viols.push(RealtimeViolation {
            root_fn: root.to_string(),
            call_chain: stack.clone(),
            kind: RealtimeViolationKind::IoEffectForbidden,
            span: func.span,
        });
    }

    for blk in &func.blocks {
        for inst in &blk.insts {
            match inst {
                MirInst::ArenaInit { region_name, .. } => {
                    out_viols.push(RealtimeViolation {
                        root_fn: root.to_string(),
                        call_chain: stack.clone(),
                        kind: RealtimeViolationKind::DynamicArenaMmap {
                            region_name: region_name.clone(),
                        },
                        span: func.span,
                    });
                }
                MirInst::ArenaAllocSlice { region_name, .. }
                | MirInst::ArenaAllocTable { region_name, .. } => {
                    out_viols.push(RealtimeViolation {
                        root_fn: root.to_string(),
                        call_chain: stack.clone(),
                        kind: RealtimeViolationKind::DynamicArenaAlloc {
                            region_name: region_name.clone(),
                        },
                        span: func.span,
                    });
                }
                MirInst::OsCall { op, span, .. } => {
                    if is_blocking_os_op(*op) {
                        out_viols.push(RealtimeViolation {
                            root_fn: root.to_string(),
                            call_chain: stack.clone(),
                            kind: RealtimeViolationKind::BlockingOsSyscall { op: *op },
                            span: *span,
                        });
                    }
                }
                MirInst::Call {
                    callee,
                    is_extern,
                    span,
                    ..
                } => {
                    if *is_extern {
                        if !certified_externs.contains(callee) {
                            out_viols.push(RealtimeViolation {
                                root_fn: root.to_string(),
                                call_chain: stack.clone(),
                                kind: RealtimeViolationKind::UncertifiedExternCall {
                                    callee: callee.clone(),
                                },
                                span: *span,
                            });
                        }
                    } else if active.contains(callee) {
                        out_viols.push(RealtimeViolation {
                            root_fn: root.to_string(),
                            call_chain: stack.clone(),
                            kind: RealtimeViolationKind::UnboundedRecursion {
                                cycle_fn: callee.clone(),
                            },
                            span: *span,
                        });
                    } else if fn_map.contains_key(callee.as_str()) {
                        stack.push(callee.clone());
                        active.insert(callee.clone());
                        dfs_check_realtime(
                            root,
                            callee,
                            fn_map,
                            certified_externs,
                            stack,
                            active,
                            visited_all,
                            max_depth,
                            out_viols,
                        );
                        active.remove(callee);
                        stack.pop();
                    }
                }
                _ => {}
            }
        }
    }
}
