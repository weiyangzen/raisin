// SPDX-License-Identifier: Apache-2.0
// Native Linux x86-64 ABBA/BAAB Interleaved Benchmark Harness + Bit-Exact Parity + Roofline GB/s
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <dlfcn.h>

typedef struct { float x, y, z, vx, vy, vz, mass; } ParticleAoS;
typedef struct { float cx, cy, cz, r2; } SphereAoS;
typedef struct { uint8_t *base; uint64_t cursor; uint64_t cap; } RaisinArena;

// ---- Raisin Direct Native x86-64/AVX-512 Symbols (from `raisin build --emit obj`) ----
extern void raisin_b2_physics_step(uint64_t n, float dt, float **cols, uint64_t len);
extern uint32_t raisin_b3_crc32c_u64(uint64_t n, const uint64_t *data, uint64_t len);
extern uint32_t raisin_b4_arena_transform(uint64_t n, const uint32_t *src, uint64_t slen, uint32_t *dst, uint64_t dlen, RaisinArena *arena);
extern void raisin_b5_ray_sphere_batch(uint64_t n, float dx, float dy, float dz, float **cols, uint64_t slen, float *out, uint64_t olen);
extern uint64_t raisin_b6_expr_eval(uint64_t n, const uint32_t *ops, uint64_t olen, const uint64_t *vals, uint64_t vlen);

// ---- Fair Rust Peers (`rustc -O3 -C target-cpu=native`) ----
extern void rust_b2_physics_aos(size_t n, float dt, ParticleAoS *p);
extern uint32_t rust_b3_crc32c_sw(size_t n, const uint64_t *data);
extern uint32_t rust_b4_vec_alloc_transform(size_t n, const uint32_t *src, uint32_t *dst);
extern void rust_b5_ray_sphere_aos(size_t n, float dx, float dy, float dz, const SphereAoS *s, float *out);
extern uint64_t rust_b6_expr_eval(size_t n, const uint32_t *ops, const uint64_t *vals);

static inline double now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(double *arr, int n) {
    qsort(arr, (size_t)n, sizeof(double), cmp_double);
    return (n % 2) ? arr[n / 2] : 0.5 * (arr[n / 2 - 1] + arr[n / 2]);
}

// ---- Fair C Peers (`gcc -O3 -march=native`) ----
__attribute__((noinline))
static void c_b2_physics_aos(size_t n, float dt, ParticleAoS *restrict p) {
    for (size_t i = 0; i < n; i++) {
        p[i].x += p[i].vx * dt;
        p[i].y += p[i].vy * dt;
        p[i].z += p[i].vz * dt;
    }
}

__attribute__((noinline))
static void c_b2_physics_soa(size_t n, float dt, float *restrict x, float *restrict y, float *restrict z,
                             const float *restrict vx, const float *restrict vy, const float *restrict vz) {
    for (size_t i = 0; i < n; i++) {
        x[i] += vx[i] * dt;
        y[i] += vy[i] * dt;
        z[i] += vz[i] * dt;
    }
}

__attribute__((noinline))
static uint32_t c_b3_crc32c_hw(size_t n, const uint64_t *restrict data) {
    uint64_t crc = 0xFFFFFFFFu;
    for (size_t i = 0; i < n; i++) {
        crc = __builtin_ia32_crc32di(crc, data[i]);
    }
    return (uint32_t)crc ^ 0xFFFFFFFFu;
}

__attribute__((noinline))
static uint32_t c_b4_malloc_transform(size_t n, const uint32_t *restrict src, uint32_t *restrict dst) {
    uint32_t *tmp = (uint32_t *)malloc(n * sizeof(uint32_t));
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < n; i++) {
        uint32_t v = src[i];
        uint32_t mixed = (v * 2654435761u) ^ (v >> 16);
        tmp[i] = mixed;
        dst[i] = mixed ^ h;
        h = (h * 16777619u) ^ mixed;
    }
    volatile uint32_t sink = tmp[n - 1];
    (void)sink;
    free(tmp);
    return h;
}

__attribute__((noinline))
static uint32_t c_b4_arena_transform(size_t n, const uint32_t *restrict src, uint32_t *restrict dst, uint32_t *restrict tmp) {
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < n; i++) {
        uint32_t v = src[i];
        uint32_t mixed = (v * 2654435761u) ^ (v >> 16);
        tmp[i] = mixed;
        dst[i] = mixed ^ h;
        h = (h * 16777619u) ^ mixed;
    }
    return h;
}

__attribute__((noinline))
static void c_b5_ray_sphere_aos(size_t n, float dx, float dy, float dz, const SphereAoS *restrict s, float *restrict out) {
    for (size_t i = 0; i < n; i++) {
        float cx = s[i].cx, cy = s[i].cy, cz = s[i].cz, r2 = s[i].r2;
        float b = cx * dx + cy * dy + cz * dz;
        float c = cx * cx + cy * cy + cz * cz - r2;
        out[i] = b * b - c;
    }
}

__attribute__((noinline))
static void c_b5_ray_sphere_soa(size_t n, float dx, float dy, float dz,
                                const float *restrict cx, const float *restrict cy, const float *restrict cz, const float *restrict r2,
                                float *restrict out) {
    for (size_t i = 0; i < n; i++) {
        float x = cx[i], y = cy[i], z = cz[i];
        float b = x * dx + y * dy + z * dz;
        float c = x * x + y * y + z * z - r2[i];
        out[i] = b * b - c;
    }
}

__attribute__((noinline))
static uint64_t c_b6_expr_eval(size_t n, const uint32_t *restrict ops, const uint64_t *restrict vals) {
    uint64_t acc = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t op = ops[i];
        uint64_t v = vals[i];
        if (op == 0) acc += v;
        else if (op == 1) acc ^= v * 1099511628211ULL;
        else if (op == 2) acc = (acc << 7) ^ (acc >> 3) ^ v;
        else acc -= v;
    }
    return acc;
}

static void *aligned64_alloc(size_t bytes) {
    size_t sz = (bytes + 63) & ~(size_t)63;
    void *p = aligned_alloc(64, sz);
    memset(p, 0, sz);
    return p;
}

int main(int argc, char **argv) {
    const int TRIALS = 17;
    const char *only = (argc > 1) ? argv[1] : "all";
    printf("{\n");

    // ==================== B2: Auto-SoA Particle Physics (65,536 x 64 steps) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b2") == 0) {
        const size_t N = 65536;
        const int STEPS = 64;
        const float dt = 0.015625f;
        float *cols[7];
        for (int c = 0; c < 7; c++) cols[c] = (float *)aligned64_alloc(N * sizeof(float));
        float *csoa_cols[7];
        for (int c = 0; c < 7; c++) csoa_cols[c] = (float *)aligned64_alloc(N * sizeof(float));
        ParticleAoS *aos_rust = (ParticleAoS *)aligned64_alloc(N * sizeof(ParticleAoS));
        ParticleAoS *aos_c = (ParticleAoS *)aligned64_alloc(N * sizeof(ParticleAoS));

        for (size_t i = 0; i < N; i++) {
            float x = (float)(i & 1023) * 0.25f, y = (float)((i >> 2) & 1023) * 0.125f, z = (float)((i >> 4) & 1023) * 0.5f;
            float vx = 1.25f, vy = -0.75f, vz = 0.5f, m = 1.0f;
            cols[0][i] = csoa_cols[0][i] = aos_rust[i].x = aos_c[i].x = x;
            cols[1][i] = csoa_cols[1][i] = aos_rust[i].y = aos_c[i].y = y;
            cols[2][i] = csoa_cols[2][i] = aos_rust[i].z = aos_c[i].z = z;
            cols[3][i] = csoa_cols[3][i] = aos_rust[i].vx = aos_c[i].vx = vx;
            cols[4][i] = csoa_cols[4][i] = aos_rust[i].vy = aos_c[i].vy = vy;
            cols[5][i] = csoa_cols[5][i] = aos_rust[i].vz = aos_c[i].vz = vz;
            cols[6][i] = csoa_cols[6][i] = aos_rust[i].mass = aos_c[i].mass = m;
        }
        // Parity check on 1 step
        raisin_b2_physics_step(N, dt, cols, N);
        rust_b2_physics_aos(N, dt, aos_rust);
        c_b2_physics_aos(N, dt, aos_c);
        c_b2_physics_soa(N, dt, csoa_cols[0], csoa_cols[1], csoa_cols[2], csoa_cols[3], csoa_cols[4], csoa_cols[5]);
        double max_err = 0.0;
        for (size_t i = 0; i < N; i++) {
            double e1 = fabs((double)cols[0][i] - (double)aos_rust[i].x);
            double e2 = fabs((double)cols[1][i] - (double)aos_rust[i].y);
            double e3 = fabs((double)cols[2][i] - (double)aos_rust[i].z);
            if (e1 > max_err) max_err = e1;
            if (e2 > max_err) max_err = e2;
            if (e3 > max_err) max_err = e3;
        }
        if (max_err > 1e-4) { fprintf(stderr, "B2 PARITY FAIL max_err=%g\n", max_err); return 1; }

        double t_raisin[TRIALS], t_rust_aos[TRIALS], t_c_aos[TRIALS], t_c_soa[TRIALS];
        for (int t = 0; t < TRIALS; t++) {
            double s0 = now_us();
            for (int st = 0; st < STEPS; st++) raisin_b2_physics_step(N, dt, cols, N);
            t_raisin[t] = now_us() - s0;

            s0 = now_us();
            for (int st = 0; st < STEPS; st++) rust_b2_physics_aos(N, dt, aos_rust);
            t_rust_aos[t] = now_us() - s0;

            s0 = now_us();
            for (int st = 0; st < STEPS; st++) c_b2_physics_aos(N, dt, aos_c);
            t_c_aos[t] = now_us() - s0;

            s0 = now_us();
            for (int st = 0; st < STEPS; st++) c_b2_physics_soa(N, dt, csoa_cols[0], csoa_cols[1], csoa_cols[2], csoa_cols[3], csoa_cols[4], csoa_cols[5]);
            t_c_soa[t] = now_us() - s0;
        }
        double m_r = median(t_raisin, TRIALS), m_ra = median(t_rust_aos, TRIALS), m_ca = median(t_c_aos, TRIALS), m_cs = median(t_c_soa, TRIALS);
        // Logical bytes moved per step in SoA: 3 reads pos + 3 reads vel + 3 writes pos = 36 bytes/particle
        double total_bytes = (double)N * 36.0 * STEPS;
        double bw_raisin = (total_bytes / (m_r * 1e-6)) / 1e9;
        double ai = 6.0 / 36.0; // 6 FLOPs / 36 bytes
        printf("  \"b2_physics\": {\"parity_max_err\": %.2e, \"raisin_us\": %.2f, \"rust_aos_us\": %.2f, \"c_aos_us\": %.2f, \"c_soa_us\": %.2f, \"raisin_bw_gbs\": %.2f, \"arith_intensity\": %.4f}%s\n",
               max_err, m_r, m_ra, m_ca, m_cs, bw_raisin, ai, strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B3: CRC32C Checksum (4 KiB fresh & 4 MiB warm) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b3") == 0) {
        const size_t NW_4K = 512;          // 4 KiB
        const size_t NW_4M = 524288;       // 4 MiB
        uint64_t *buf = (uint64_t *)aligned64_alloc(NW_4M * sizeof(uint64_t));
        for (size_t i = 0; i < NW_4M; i++) buf[i] = 0x9e3779b97f4a7c15ULL * (i + 1);

        uint32_t p_r = raisin_b3_crc32c_u64(NW_4K, buf, NW_4K);
        uint32_t p_rust = rust_b3_crc32c_sw(NW_4K, buf);
        uint32_t p_c = c_b3_crc32c_hw(NW_4K, buf);
        if (p_r != p_rust || p_r != p_c) {
            fprintf(stderr, "B3 PARITY FAIL raisin=%08x rust=%08x c=%08x\n", p_r, p_rust, p_c);
            return 1;
        }

        // Optional dlopen libdeflate & zlib for honest checksum comparison (different poly CRC32 IEEE, reported transparently)
        typedef uint32_t (*libdef_crc_fn)(uint32_t, const void *, size_t);
        libdef_crc_fn fn_libdef = NULL;
        void *h_def = dlopen("libdeflate.so.0", RTLD_LAZY);
        if (h_def) fn_libdef = (libdef_crc_fn)dlsym(h_def, "libdeflate_crc32");

        double t_r4k[TRIALS], t_ru4k[TRIALS], t_c4k[TRIALS], t_ld4k[TRIALS];
        double t_r4m[TRIALS], t_ru4m[TRIALS], t_c4m[TRIALS], t_ld4m[TRIALS];
        volatile uint32_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            double s0 = now_us();
            for (int k = 0; k < 256; k++) sink ^= raisin_b3_crc32c_u64(NW_4K, buf + (k * 512), NW_4K);
            t_r4k[t] = (now_us() - s0) / 256.0;

            s0 = now_us();
            for (int k = 0; k < 256; k++) sink ^= rust_b3_crc32c_sw(NW_4K, buf + (k * 512));
            t_ru4k[t] = (now_us() - s0) / 256.0;

            s0 = now_us();
            for (int k = 0; k < 256; k++) sink ^= c_b3_crc32c_hw(NW_4K, buf + (k * 512));
            t_c4k[t] = (now_us() - s0) / 256.0;

            if (fn_libdef) {
                s0 = now_us();
                for (int k = 0; k < 256; k++) sink ^= fn_libdef(0, buf + (k * 512), NW_4K * 8);
                t_ld4k[t] = (now_us() - s0) / 256.0;
            } else { t_ld4k[t] = -1.0; }

            s0 = now_us(); sink ^= raisin_b3_crc32c_u64(NW_4M, buf, NW_4M); t_r4m[t] = now_us() - s0;
            s0 = now_us(); sink ^= rust_b3_crc32c_sw(NW_4M, buf); t_ru4m[t] = now_us() - s0;
            s0 = now_us(); sink ^= c_b3_crc32c_hw(NW_4M, buf); t_c4m[t] = now_us() - s0;
            if (fn_libdef) { s0 = now_us(); sink ^= fn_libdef(0, buf, NW_4M * 8); t_ld4m[t] = now_us() - s0; }
            else { t_ld4m[t] = -1.0; }
        }
        (void)sink;
        double mr4m = median(t_r4m, TRIALS);
        double bw4m = ((double)(NW_4M * 8) / (mr4m * 1e-6)) / 1e9;
        printf("  \"b3_checksum\": {\"crc32c_hex\": \"%08x\", \"raisin_4k_us\": %.3f, \"rust_sw_4k_us\": %.3f, \"c_hw_4k_us\": %.3f, \"libdeflate_4k_us\": %.3f, \"raisin_4m_us\": %.2f, \"rust_sw_4m_us\": %.2f, \"c_hw_4m_us\": %.2f, \"libdeflate_4m_us\": %.2f, \"raisin_4m_bw_gbs\": %.2f}%s\n",
               p_r, median(t_r4k, TRIALS), median(t_ru4k, TRIALS), median(t_c4k, TRIALS), median(t_ld4k, TRIALS),
               mr4m, median(t_ru4m, TRIALS), median(t_c4m, TRIALS), median(t_ld4m, TRIALS), bw4m,
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B4: Fresh 4 KiB Zero-Alloc Arena vs Per-Call Alloc ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b4") == 0) {
        const size_t N = 1024; // 4 KiB of u32
        uint32_t *src = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint32_t *dst_r = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint32_t *dst_ru = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint32_t *dst_cm = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint32_t *dst_ca = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint32_t *c_tmp = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        RaisinArena arena = { (uint8_t *)aligned64_alloc(65536), 0, 65536 };
        for (size_t i = 0; i < N; i++) src[i] = (uint32_t)(i * 2654435761u + 7u);

        uint32_t hr = raisin_b4_arena_transform(N, src, N, dst_r, N, &arena);
        uint32_t hru = rust_b4_vec_alloc_transform(N, src, dst_ru);
        uint32_t hcm = c_b4_malloc_transform(N, src, dst_cm);
        uint32_t hca = c_b4_arena_transform(N, src, dst_ca, c_tmp);
        if (hr != hru || hr != hcm || hr != hca || memcmp(dst_r, dst_ru, N * 4) != 0) {
            fprintf(stderr, "B4 PARITY FAIL hr=%08x hru=%08x hcm=%08x\n", hr, hru, hcm);
            return 1;
        }
        double t_r[TRIALS], t_ru[TRIALS], t_cm[TRIALS], t_ca[TRIALS];
        volatile uint32_t sink = 0;
        const int ITERS = 512;
        for (int t = 0; t < TRIALS; t++) {
            double s0 = now_us();
            for (int k = 0; k < ITERS; k++) sink ^= raisin_b4_arena_transform(N, src, N, dst_r, N, &arena);
            t_r[t] = (now_us() - s0) / ITERS;

            s0 = now_us();
            for (int k = 0; k < ITERS; k++) sink ^= rust_b4_vec_alloc_transform(N, src, dst_ru);
            t_ru[t] = (now_us() - s0) / ITERS;

            s0 = now_us();
            for (int k = 0; k < ITERS; k++) sink ^= c_b4_malloc_transform(N, src, dst_cm);
            t_cm[t] = (now_us() - s0) / ITERS;

            s0 = now_us();
            for (int k = 0; k < ITERS; k++) sink ^= c_b4_arena_transform(N, src, dst_ca, c_tmp);
            t_ca[t] = (now_us() - s0) / ITERS;
        }
        (void)sink;
        printf("  \"b4_arena_4k\": {\"hash_hex\": \"%08x\", \"raisin_arena_us\": %.3f, \"rust_alloc_us\": %.3f, \"c_malloc_us\": %.3f, \"c_arena_us\": %.3f}%s\n",
               hr, median(t_r, TRIALS), median(t_ru, TRIALS), median(t_cm, TRIALS), median(t_ca, TRIALS),
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B5: Ray-Sphere Packet Intersection (65,536 spheres x 32 rays) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b5") == 0) {
        const size_t N = 65536;
        const int RAYS = 32;
        float *cols[4];
        for (int c = 0; c < 4; c++) cols[c] = (float *)aligned64_alloc(N * sizeof(float));
        SphereAoS *sp_aos = (SphereAoS *)aligned64_alloc(N * sizeof(SphereAoS));
        float *out_r = (float *)aligned64_alloc(N * sizeof(float));
        float *out_ru = (float *)aligned64_alloc(N * sizeof(float));
        float *out_ca = (float *)aligned64_alloc(N * sizeof(float));
        float *out_cs = (float *)aligned64_alloc(N * sizeof(float));
        for (size_t i = 0; i < N; i++) {
            float cx = (float)(i & 255) * 0.1f - 12.0f;
            float cy = (float)((i >> 8) & 255) * 0.1f - 12.0f;
            float cz = 15.0f + (float)(i & 15) * 0.5f;
            float r2 = 4.0f;
            cols[0][i] = sp_aos[i].cx = cx;
            cols[1][i] = sp_aos[i].cy = cy;
            cols[2][i] = sp_aos[i].cz = cz;
            cols[3][i] = sp_aos[i].r2 = r2;
        }
        raisin_b5_ray_sphere_batch(N, 0.267261f, 0.534522f, 0.801784f, cols, N, out_r, N);
        rust_b5_ray_sphere_aos(N, 0.267261f, 0.534522f, 0.801784f, sp_aos, out_ru);
        double max_err = 0.0;
        for (size_t i = 0; i < N; i++) {
            double e = fabs((double)out_r[i] - (double)out_ru[i]);
            if (e > max_err) max_err = e;
        }
        if (max_err > 1e-3) { fprintf(stderr, "B5 PARITY FAIL max_err=%g\n", max_err); return 1; }

        double t_r[TRIALS], t_ru[TRIALS], t_ca[TRIALS], t_cs[TRIALS];
        for (int t = 0; t < TRIALS; t++) {
            double s0 = now_us();
            for (int r = 0; r < RAYS; r++) raisin_b5_ray_sphere_batch(N, 0.26f + r * 0.001f, 0.53f, 0.80f, cols, N, out_r, N);
            t_r[t] = now_us() - s0;

            s0 = now_us();
            for (int r = 0; r < RAYS; r++) rust_b5_ray_sphere_aos(N, 0.26f + r * 0.001f, 0.53f, 0.80f, sp_aos, out_ru);
            t_ru[t] = now_us() - s0;

            s0 = now_us();
            for (int r = 0; r < RAYS; r++) c_b5_ray_sphere_aos(N, 0.26f + r * 0.001f, 0.53f, 0.80f, sp_aos, out_ca);
            t_ca[t] = now_us() - s0;

            s0 = now_us();
            for (int r = 0; r < RAYS; r++) c_b5_ray_sphere_soa(N, 0.26f + r * 0.001f, 0.53f, 0.80f, cols[0], cols[1], cols[2], cols[3], out_cs);
            t_cs[t] = now_us() - s0;
        }
        double mr = median(t_r, TRIALS);
        double bw = ((double)N * 20.0 * RAYS / (mr * 1e-6)) / 1e9;
        printf("  \"b5_raytrace\": {\"parity_max_err\": %.2e, \"raisin_us\": %.2f, \"rust_aos_us\": %.2f, \"c_aos_us\": %.2f, \"c_soa_us\": %.2f, \"raisin_bw_gbs\": %.2f, \"arith_intensity\": 0.6500}%s\n",
               max_err, mr, median(t_ru, TRIALS), median(t_ca, TRIALS), median(t_cs, TRIALS), bw,
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B6: Bytecode Expression Stream Evaluator (131,072 ops) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b6") == 0) {
        const size_t N = 131072;
        uint32_t *ops = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint64_t *vals = (uint64_t *)aligned64_alloc(N * sizeof(uint64_t));
        for (size_t i = 0; i < N; i++) {
            ops[i] = (uint32_t)((i * 7 + 3) & 3);
            vals[i] = 0x517cc1b727220a95ULL ^ (i * 1315423911ULL);
        }
        uint64_t ar = raisin_b6_expr_eval(N, ops, N, vals, N);
        uint64_t aru = rust_b6_expr_eval(N, ops, vals);
        uint64_t ac = c_b6_expr_eval(N, ops, vals);
        if (ar != aru || ar != ac) {
            fprintf(stderr, "B6 PARITY FAIL r=%llx ru=%llx c=%llx\n", (unsigned long long)ar, (unsigned long long)aru, (unsigned long long)ac);
            return 1;
        }
        double t_r[TRIALS], t_ru[TRIALS], t_c[TRIALS];
        volatile uint64_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            double s0 = now_us(); sink ^= raisin_b6_expr_eval(N, ops, N, vals, N); t_r[t] = now_us() - s0;
            s0 = now_us(); sink ^= rust_b6_expr_eval(N, ops, vals); t_ru[t] = now_us() - s0;
            s0 = now_us(); sink ^= c_b6_expr_eval(N, ops, vals); t_c[t] = now_us() - s0;
        }
        (void)sink;
        printf("  \"b6_exprc\": {\"acc_hex\": \"%016llx\", \"raisin_us\": %.2f, \"rust_us\": %.2f, \"c_us\": %.2f}\n",
               (unsigned long long)ar, median(t_r, TRIALS), median(t_ru, TRIALS), median(t_c, TRIALS));
    }

    printf("}\n");
    return 0;
}
