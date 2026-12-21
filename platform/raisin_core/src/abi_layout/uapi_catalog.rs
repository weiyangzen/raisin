// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Canonical Linux Kernel UAPI struct definitions in Raisin `@repr(C)`/`@repr(packed)` syntax
//! and live 3-compiler (`gcc`, `aarch64-linux-gnu-gcc`, `riscv64-linux-gnu-gcc`) cross-checker (RSN-Z-003).

use crate::abi_layout::engine::AbiLayoutEngine;
use crate::abi_layout::tactics::{prove_alignof, prove_offsetof, prove_sizeof};
use crate::abi_layout::target_abi::TargetAbi;
use crate::types_sys::compound::SysTypeRegistry;
use crate::types_sys::parse_check::parse_sys_types;
use std::collections::BTreeMap;
use std::process::Command;

/// Real Linux Kernel UAPI structs expressed in Raisin systems type syntax (`RSN-Z-002` + `RSN-Z-003`).
pub const LINUX_UAPI_RSN_SRC: &str = r#"
module linux_uapi_abi;

@repr(C)
union epoll_data_t {
    ptr: RawPtrMut<u8>,
    fd: i32,
    u32_val: u32,
    u64_val: u64,
}

@repr(target_packed_x86)
struct epoll_event {
    events: u32,
    data: epoll_data_t,
}

@repr(C)
struct drm_mode_atomic {
    flags: u32,
    count_objs: u32,
    objs_ptr: u64,
    count_props_ptr: u64,
    props_ptr: u64,
    prop_values_ptr: u64,
    reserved: u64,
    user_data: u64,
}

@repr(C)
struct timeval {
    tv_sec: i64,
    tv_usec: i64,
}

@repr(C)
struct v4l2_timecode {
    kind: u32,
    flags: u32,
    frames: u8,
    seconds: u8,
    minutes: u8,
    hours: u8,
    userbits: [u8; 4],
}

@repr(C)
union v4l2_buf_m {
    offset: u32,
    userptr: u64,
    planes: RawPtrMut<u8>,
    fd: i32,
}

@repr(C)
union v4l2_buf_req {
    request_fd: i32,
    reserved: u32,
}

@repr(C)
struct v4l2_buffer {
    index: u32,
    kind: u32,
    bytesused: u32,
    flags: u32,
    field: u32,
    timestamp: timeval,
    timecode: v4l2_timecode,
    sequence: u32,
    memory: u32,
    m: v4l2_buf_m,
    length: u32,
    reserved2: u32,
    req: v4l2_buf_req,
}

@repr(C)
struct binder_write_read {
    write_size: u64,
    write_consumed: u64,
    write_buffer: u64,
    read_size: u64,
    read_consumed: u64,
    read_buffer: u64,
}

@repr(C)
struct io_sqring_offsets {
    head: u32,
    tail: u32,
    ring_mask: u32,
    ring_entries: u32,
    flags: u32,
    dropped: u32,
    array: u32,
    resv1: u32,
    user_addr: u64,
}

@repr(C)
struct io_cqring_offsets {
    head: u32,
    tail: u32,
    ring_mask: u32,
    ring_entries: u32,
    overflow: u32,
    cqes: u32,
    flags: u32,
    resv1: u32,
    user_addr: u64,
}

@repr(C)
struct io_uring_params {
    sq_entries: u32,
    cq_entries: u32,
    flags: u32,
    sq_thread_cpu: u32,
    sq_thread_idle: u32,
    features: u32,
    wq_fd: u32,
    resv: [u32; 3],
    sq_off: io_sqring_offsets,
    cq_off: io_cqring_offsets,
}

@repr(C)
struct sockaddr_qrtr {
    sq_family: u16,
    sq_node: u32,
    sq_port: u32,
}

@repr(C)
struct timespec {
    tv_sec: i64,
    tv_nsec: i64,
}
"#;

pub fn build_linux_uapi_registry() -> Result<SysTypeRegistry, String> {
    parse_sys_types(LINUX_UAPI_RSN_SRC).map_err(|errs| format!("UAPI parse failed: {:?}", errs))
}

#[derive(Debug, Clone)]
pub struct UapiFieldSpec {
    pub rsn_field: &'static str,
    pub c_field: &'static str,
}

#[derive(Debug, Clone)]
pub struct UapiStructSpec {
    pub rsn_name: &'static str,
    pub c_type: &'static str,
    pub fields: &'static [UapiFieldSpec],
}

pub const UAPI_SPECS: &[UapiStructSpec] = &[
    UapiStructSpec {
        rsn_name: "epoll_event",
        c_type: "struct epoll_event",
        fields: &[
            UapiFieldSpec { rsn_field: "events", c_field: "events" },
            UapiFieldSpec { rsn_field: "data", c_field: "data" },
        ],
    },
    UapiStructSpec {
        rsn_name: "drm_mode_atomic",
        c_type: "struct drm_mode_atomic",
        fields: &[
            UapiFieldSpec { rsn_field: "flags", c_field: "flags" },
            UapiFieldSpec { rsn_field: "count_objs", c_field: "count_objs" },
            UapiFieldSpec { rsn_field: "objs_ptr", c_field: "objs_ptr" },
            UapiFieldSpec { rsn_field: "count_props_ptr", c_field: "count_props_ptr" },
            UapiFieldSpec { rsn_field: "props_ptr", c_field: "props_ptr" },
            UapiFieldSpec { rsn_field: "prop_values_ptr", c_field: "prop_values_ptr" },
            UapiFieldSpec { rsn_field: "reserved", c_field: "reserved" },
            UapiFieldSpec { rsn_field: "user_data", c_field: "user_data" },
        ],
    },
    UapiStructSpec {
        rsn_name: "v4l2_buffer",
        c_type: "struct v4l2_buffer",
        fields: &[
            UapiFieldSpec { rsn_field: "index", c_field: "index" },
            UapiFieldSpec { rsn_field: "kind", c_field: "type" },
            UapiFieldSpec { rsn_field: "bytesused", c_field: "bytesused" },
            UapiFieldSpec { rsn_field: "flags", c_field: "flags" },
            UapiFieldSpec { rsn_field: "field", c_field: "field" },
            UapiFieldSpec { rsn_field: "timestamp", c_field: "timestamp" },
            UapiFieldSpec { rsn_field: "timecode", c_field: "timecode" },
            UapiFieldSpec { rsn_field: "sequence", c_field: "sequence" },
            UapiFieldSpec { rsn_field: "memory", c_field: "memory" },
            UapiFieldSpec { rsn_field: "m", c_field: "m" },
            UapiFieldSpec { rsn_field: "length", c_field: "length" },
            UapiFieldSpec { rsn_field: "reserved2", c_field: "reserved2" },
            UapiFieldSpec { rsn_field: "req", c_field: "request_fd" },
        ],
    },
    UapiStructSpec {
        rsn_name: "binder_write_read",
        c_type: "struct binder_write_read",
        fields: &[
            UapiFieldSpec { rsn_field: "write_size", c_field: "write_size" },
            UapiFieldSpec { rsn_field: "write_consumed", c_field: "write_consumed" },
            UapiFieldSpec { rsn_field: "write_buffer", c_field: "write_buffer" },
            UapiFieldSpec { rsn_field: "read_size", c_field: "read_size" },
            UapiFieldSpec { rsn_field: "read_consumed", c_field: "read_consumed" },
            UapiFieldSpec { rsn_field: "read_buffer", c_field: "read_buffer" },
        ],
    },
    UapiStructSpec {
        rsn_name: "io_uring_params",
        c_type: "struct io_uring_params",
        fields: &[
            UapiFieldSpec { rsn_field: "sq_entries", c_field: "sq_entries" },
            UapiFieldSpec { rsn_field: "cq_entries", c_field: "cq_entries" },
            UapiFieldSpec { rsn_field: "flags", c_field: "flags" },
            UapiFieldSpec { rsn_field: "sq_thread_cpu", c_field: "sq_thread_cpu" },
            UapiFieldSpec { rsn_field: "sq_thread_idle", c_field: "sq_thread_idle" },
            UapiFieldSpec { rsn_field: "features", c_field: "features" },
            UapiFieldSpec { rsn_field: "wq_fd", c_field: "wq_fd" },
            UapiFieldSpec { rsn_field: "resv", c_field: "resv" },
            UapiFieldSpec { rsn_field: "sq_off", c_field: "sq_off" },
            UapiFieldSpec { rsn_field: "cq_off", c_field: "cq_off" },
        ],
    },
    UapiStructSpec {
        rsn_name: "sockaddr_qrtr",
        c_type: "struct sockaddr_qrtr",
        fields: &[
            UapiFieldSpec { rsn_field: "sq_family", c_field: "sq_family" },
            UapiFieldSpec { rsn_field: "sq_node", c_field: "sq_node" },
            UapiFieldSpec { rsn_field: "sq_port", c_field: "sq_port" },
        ],
    },
    UapiStructSpec {
        rsn_name: "timespec",
        c_type: "struct timespec",
        fields: &[
            UapiFieldSpec { rsn_field: "tv_sec", c_field: "tv_sec" },
            UapiFieldSpec { rsn_field: "tv_nsec", c_field: "tv_nsec" },
        ],
    },
];

fn generate_uapi_probe_c() -> String {
    let mut s = String::from(
        "#include <stddef.h>\n\
         #include <stdint.h>\n\
         #include <time.h>\n\
         #include <sys/epoll.h>\n\
         #include <drm/drm_mode.h>\n\
         #include <linux/videodev2.h>\n\
         #include <linux/android/binder.h>\n\
         #include <linux/io_uring.h>\n\
         #include <linux/qrtr.h>\n\
         #define EMIT(NAME, VAL) __asm__(\"\\n/* UAPI_KV \" #NAME \"=%c0 */\\n\" :: \"i\"(VAL))\n\
         void zroid_uapi_probe(void) {\n",
    );
    for spec in UAPI_SPECS {
        s.push_str(&format!(
            "    EMIT({}__size, sizeof({}));\n    EMIT({}__align, _Alignof({}));\n",
            spec.rsn_name, spec.c_type, spec.rsn_name, spec.c_type
        ));
        for f in spec.fields {
            s.push_str(&format!(
                "    EMIT({}__{}, offsetof({}, {}));\n",
                spec.rsn_name, f.rsn_field, spec.c_type, f.c_field
            ));
        }
    }
    s.push_str("}\n");
    s
}

/// Runs the real host/cross GCC compiler (`gcc`, `aarch64-linux-gnu-gcc`, `riscv64-linux-gnu-gcc`)
/// to extract exact kernel UAPI `sizeof`/`_Alignof`/`offsetof` constants directly from Linux headers.
pub fn probe_real_gcc_uapi(target: TargetAbi) -> Result<BTreeMap<String, u64>, String> {
    let cc = target.gcc_command();
    let probe_c = generate_uapi_probe_c();
    let pid = std::process::id();
    let tmp_path = std::env::temp_dir().join(format!("raisin_uapi_probe_{}_{}.c", target.name(), pid));
    std::fs::write(&tmp_path, &probe_c).map_err(|e| format!("write probe failed: {}", e))?;

    let out = Command::new(cc)
        .args(["-O2", "-S", "-x", "c"])
        .arg(&tmp_path)
        .args(["-o", "-"])
        .output();
    let _ = std::fs::remove_file(&tmp_path);

    let out = out.map_err(|e| format!("failed spawning {}: {}", cc, e))?;
    if !out.status.success() {
        return Err(format!(
            "{} failed: {}",
            cc,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let asm_txt = String::from_utf8_lossy(&out.stdout);
    let mut map = BTreeMap::new();
    for line in asm_txt.lines() {
        if let Some(pos) = line.find("UAPI_KV ") {
            let rest = &line[pos + "UAPI_KV ".len()..];
            let token = rest.split_whitespace().next().unwrap_or("");
            if let Some((k, v_str)) = token.split_once('=') {
                let clean = v_str.trim_start_matches('$').trim_start_matches('#');
                let val = clean
                    .parse::<u64>()
                    .map_err(|e| format!("parse constant '{}' failed: {}", v_str, e))?;
                map.insert(k.to_string(), val);
            }
        }
    }
    if map.is_empty() {
        return Err(format!("{} emitted 0 UAPI_KV constants", cc));
    }
    Ok(map)
}

#[derive(Debug, Clone)]
pub struct UapiParitySummary {
    pub target: TargetAbi,
    pub structs_verified: usize,
    pub fields_verified: usize,
    pub certs_verified: usize,
}

/// Cross-checks `AbiLayoutEngine` + `RaisinTT` layout proof certificates against REAL GCC UAPI output.
pub fn cross_check_real_gcc_uapi(target: TargetAbi) -> Result<UapiParitySummary, String> {
    let reg = build_linux_uapi_registry()?;
    let gcc_vals = probe_real_gcc_uapi(target)?;
    let mut engine = AbiLayoutEngine::new(target, &reg);

    let mut structs_verified = 0usize;
    let mut fields_verified = 0usize;
    let mut certs_verified = 0usize;

    for spec in UAPI_SPECS {
        let k_size = format!("{}__size", spec.rsn_name);
        let k_align = format!("{}__align", spec.rsn_name);
        let exp_size = *gcc_vals
            .get(&k_size)
            .ok_or_else(|| format!("missing GCC key {}", k_size))?;
        let exp_align = *gcc_vals
            .get(&k_align)
            .ok_or_else(|| format!("missing GCC key {}", k_align))?;

        let c_sz = prove_sizeof(&mut engine, spec.rsn_name, exp_size)
            .map_err(|d| format!("{}: {}", target.name(), d.message))?;
        c_sz.verify_cert()?;
        certs_verified += 1;

        let c_al = prove_alignof(&mut engine, spec.rsn_name, exp_align)
            .map_err(|d| format!("{}: {}", target.name(), d.message))?;
        c_al.verify_cert()?;
        certs_verified += 1;

        for f in spec.fields {
            let k_off = format!("{}__{}", spec.rsn_name, f.rsn_field);
            let exp_off = *gcc_vals
                .get(&k_off)
                .ok_or_else(|| format!("missing GCC key {}", k_off))?;
            let c_off = prove_offsetof(&mut engine, spec.rsn_name, f.rsn_field, exp_off)
                .map_err(|d| format!("{}: {}", target.name(), d.message))?;
            c_off.verify_cert()?;
            fields_verified += 1;
            certs_verified += 1;
        }
        structs_verified += 1;
    }

    Ok(UapiParitySummary {
        target,
        structs_verified,
        fields_verified,
        certs_verified,
    })
}
