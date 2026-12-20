// SPDX-License-Identifier: LicenseRef-MITNC-1.0
// Native Linux x86-64 ABBA/BAAB Interleaved Benchmark Harness + P1-03 NaN-Safe Full-Column & Odd-Tail Parity + Roofline GB/s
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

// ---- Raisin Direct Native x86-64/AVX2/AVX-512 Symbols (from `raisin build --emit obj`) ----
extern void raisin_b2_physics_step(uint64_t n, float dt, float **cols, uint64_t len);
extern uint32_t raisin_b3_crc32c_u64(uint64_t n, const uint64_t *data, uint64_t len);
extern uint32_t raisin_b4_arena_transform(uint64_t n, const uint32_t *src, uint64_t slen, uint32_t *dst, uint64_t dlen, RaisinArena *arena);
extern void raisin_b5_ray_sphere_batch(uint64_t n, float dx, float dy, float dz, float **cols, uint64_t slen, float *out, uint64_t olen);
extern uint64_t raisin_b6_expr_eval(uint64_t n, const uint32_t *ops, uint64_t olen, const uint64_t *vals, uint64_t vlen);
extern uint64_t raisin_b8_json_scan(uint64_t n, const uint8_t *data, uint64_t dlen);
extern uint64_t raisin_b9_hashmap_bench(uint64_t n, const uint64_t *keys, uint64_t klen, uint64_t *table, uint64_t tlen, uint64_t cap_mask);

// ---- Fair Rust Peers (`rustc -O3 -C target-cpu=native`) ----
extern void rust_b2_physics_aos(size_t n, float dt, ParticleAoS *p);
extern uint32_t rust_b3_crc32c_sw(size_t n, const uint64_t *data);
extern uint32_t rust_b4_vec_alloc_transform(size_t n, const uint32_t *src, uint32_t *dst);
extern void rust_b5_ray_sphere_aos(size_t n, float dx, float dy, float dz, const SphereAoS *s, float *out);
extern uint64_t rust_b6_expr_eval(size_t n, const uint32_t *ops, const uint64_t *vals);
extern uint64_t rust_b8_json_scan(size_t n, const uint8_t *data);
extern uint64_t rust_b9_hashmap_bench(size_t n, const uint64_t *keys, uint64_t *table, uint64_t cap_mask);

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

// P1-03: Explicit !isfinite/isnan/isinf rejection (never rely on `e > max_err` which is false for NaN!)
static int check_f32_close(const char *tag, size_t idx, float got, float exp, double tol, double *max_err) {
    if (!isfinite(got) || !isfinite(exp)) {
        fprintf(stderr, "%s NON-FINITE PARITY FAIL at idx=%zu got=%g exp=%g\n", tag, idx, (double)got, (double)exp);
        return 0;
    }
    double e = fabs((double)got - (double)exp);
    if (!isfinite(e)) {
        fprintf(stderr, "%s NON-FINITE ERR at idx=%zu\n", tag, idx);
        return 0;
    }
    if (e > *max_err) *max_err = e;
    if (e > tol) {
        fprintf(stderr, "%s PARITY FAIL at idx=%zu got=%g exp=%g err=%g > tol=%g\n", tag, idx, (double)got, (double)exp, e, tol);
        return 0;
    }
    return 1;
}

static int check_f32_exact_bits(const char *tag, size_t idx, float got, float exp) {
    uint32_t bg = 0, be = 0;
    memcpy(&bg, &got, sizeof(bg));
    memcpy(&be, &exp, sizeof(be));
    if (bg != be) {
        fprintf(stderr, "%s UNTOUCHED/CANARY CORRUPTION at idx=%zu got=0x%08x exp=0x%08x\n", tag, idx, bg, be);
        return 0;
    }
    return 1;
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

__attribute__((noinline))
static uint64_t c_b8_json_scan(size_t n, const uint8_t *restrict data) {
    uint64_t objs = 0, arrs = 0, strs = 0, nums = 0;
    uint64_t in_str = 0, esc = 0, in_num = 0;
    for (size_t i = 0; i < n; i++) {
        uint8_t c = data[i];
        if (in_str) {
            if (esc) { esc = 0; }
            else if (c == '\\') { esc = 1; }
            else if (c == '"') { in_str = 0; }
        } else {
            if (c == '"') { in_str = 1; in_num = 0; strs++; }
            else if (c == '{') { in_num = 0; objs++; }
            else if (c == '[') { in_num = 0; arrs++; }
            else if (c >= '0' && c <= '9') { if (!in_num) { in_num = 1; nums++; } }
            else { in_num = 0; }
        }
    }
    return (objs << 42) ^ (arrs << 28) ^ (strs << 14) ^ nums;
}

__attribute__((noinline))
static uint64_t c_b9_hashmap_bench(size_t n, const uint64_t *restrict keys, uint64_t *restrict table, uint64_t cap_mask) {
    size_t tbl_words = (size_t)((cap_mask + 1ULL) << 1);
    memset(table, 0, tbl_words * sizeof(uint64_t));
    for (size_t i = 0; i < n; i++) {
        uint64_t k = keys[i];
        uint64_t v = k ^ 6148914691236517205ULL;
        uint64_t h = (k ^ 14695981039346656037ULL) * 1099511628211ULL;
        uint64_t slot = (h ^ (h >> 32)) & cap_mask;
        for (;;) {
            size_t idx = (size_t)(slot << 1);
            uint64_t cur = table[idx];
            if (cur == 0 || cur == k) {
                table[idx] = k;
                table[idx + 1] = v;
                break;
            }
            slot = (slot + 1) & cap_mask;
        }
    }
    uint64_t acc = 0;
    for (size_t q = 0; q < n; q++) {
        uint64_t k = keys[q];
        uint64_t h = (k ^ 14695981039346656037ULL) * 1099511628211ULL;
        uint64_t slot = (h ^ (h >> 32)) & cap_mask;
        for (;;) {
            size_t idx = (size_t)(slot << 1);
            uint64_t cur = table[idx];
            if (cur == k) { acc ^= table[idx + 1]; break; }
            if (cur == 0) { break; }
            slot = (slot + 1) & cap_mask;
        }
    }
    size_t half = n >> 1;
    for (size_t m = 0; m < half; m++) {
        uint64_t k = keys[m] ^ 12297829382473034410ULL;
        uint64_t h = (k ^ 14695981039346656037ULL) * 1099511628211ULL;
        uint64_t slot = (h ^ (h >> 32)) & cap_mask;
        for (;;) {
            size_t idx = (size_t)(slot << 1);
            uint64_t cur = table[idx];
            if (cur == k) { acc ^= table[idx + 1]; break; }
            if (cur == 0) { acc += 1; break; }
            slot = (slot + 1) & cap_mask;
        }
    }
    return acc;
}

static void *aligned64_alloc(size_t bytes) {
    size_t sz = (bytes + 63) & ~(size_t)63;
    if (sz == 0) sz = 64;
    void *p = aligned_alloc(64, sz);
    if (!p) { fprintf(stderr, "aligned_alloc failed\n"); exit(2); }
    memset(p, 0, sz);
    return p;
}

static int verify_b2_size(size_t n, float dt, double *out_max_err) {
    const size_t CANARY = 16;
    const float CANARY_VAL = 1337.25f;
    float *cols[7], *csoa[7], *init_ro[4];
    for (int c = 0; c < 7; c++) {
        cols[c] = (float *)aligned64_alloc((n + CANARY) * sizeof(float));
        csoa[c] = (float *)aligned64_alloc((n + CANARY) * sizeof(float));
    }
    for (int c = 0; c < 4; c++) init_ro[c] = (float *)aligned64_alloc((n + CANARY) * sizeof(float));
    ParticleAoS *aos_rust = (ParticleAoS *)aligned64_alloc(n * sizeof(ParticleAoS));
    ParticleAoS *aos_c = (ParticleAoS *)aligned64_alloc(n * sizeof(ParticleAoS));

    for (size_t i = 0; i < n; i++) {
        float x = (float)(i & 1023) * 0.25f, y = (float)((i >> 2) & 1023) * 0.125f, z = (float)((i >> 4) & 1023) * 0.5f;
        float vx = 1.25f + (float)(i & 7) * 0.0625f, vy = -0.75f, vz = 0.5f, m = 1.0f + (float)(i & 3);
        cols[0][i] = csoa[0][i] = aos_rust[i].x = aos_c[i].x = x;
        cols[1][i] = csoa[1][i] = aos_rust[i].y = aos_c[i].y = y;
        cols[2][i] = csoa[2][i] = aos_rust[i].z = aos_c[i].z = z;
        cols[3][i] = csoa[3][i] = init_ro[0][i] = aos_rust[i].vx = aos_c[i].vx = vx;
        cols[4][i] = csoa[4][i] = init_ro[1][i] = aos_rust[i].vy = aos_c[i].vy = vy;
        cols[5][i] = csoa[5][i] = init_ro[2][i] = aos_rust[i].vz = aos_c[i].vz = vz;
        cols[6][i] = csoa[6][i] = init_ro[3][i] = aos_rust[i].mass = aos_c[i].mass = m;
    }
    for (int c = 0; c < 7; c++) {
        for (size_t k = 0; k < CANARY; k++) {
            cols[c][n + k] = CANARY_VAL;
            csoa[c][n + k] = CANARY_VAL;
        }
    }

    raisin_b2_physics_step(n, dt, cols, n);
    rust_b2_physics_aos(n, dt, aos_rust);
    c_b2_physics_aos(n, dt, aos_c);
    c_b2_physics_soa(n, dt, csoa[0], csoa[1], csoa[2], csoa[3], csoa[4], csoa[5]);

    for (size_t i = 0; i < n; i++) {
        if (!check_f32_close("B2.x(rust)", i, cols[0][i], aos_rust[i].x, 1e-4, out_max_err)) return 0;
        if (!check_f32_close("B2.y(rust)", i, cols[1][i], aos_rust[i].y, 1e-4, out_max_err)) return 0;
        if (!check_f32_close("B2.z(rust)", i, cols[2][i], aos_rust[i].z, 1e-4, out_max_err)) return 0;
        if (!check_f32_close("B2.x(csoa)", i, cols[0][i], csoa[0][i], 1e-4, out_max_err)) return 0;
        if (!check_f32_close("B2.y(csoa)", i, cols[1][i], csoa[1][i], 1e-4, out_max_err)) return 0;
        if (!check_f32_close("B2.z(csoa)", i, cols[2][i], csoa[2][i], 1e-4, out_max_err)) return 0;
        // Untouched columns (vx, vy, vz, mass) MUST remain bit-exact!
        for (int c = 0; c < 4; c++) {
            if (!check_f32_exact_bits("B2.untouched", i, cols[3 + c][i], init_ro[c][i])) return 0;
        }
    }
    // Past-end canary tail MUST remain untouched on every column (catches unmasked EVEX/VEX tail overrun!)
    for (int c = 0; c < 7; c++) {
        for (size_t k = 0; k < CANARY; k++) {
            if (!check_f32_exact_bits("B2.canary", n + k, cols[c][n + k], CANARY_VAL)) return 0;
        }
    }
    for (int c = 0; c < 7; c++) { free(cols[c]); free(csoa[c]); }
    for (int c = 0; c < 4; c++) free(init_ro[c]);
    free(aos_rust); free(aos_c);
    return 1;
}

static int verify_b5_size(size_t n, double *out_max_err) {
    const size_t CANARY = 16;
    const float CANARY_VAL = -991.5f;
    float *cols[4], *init_ro[4];
    for (int c = 0; c < 4; c++) {
        cols[c] = (float *)aligned64_alloc((n + CANARY) * sizeof(float));
        init_ro[c] = (float *)aligned64_alloc((n + CANARY) * sizeof(float));
    }
    SphereAoS *sp_aos = (SphereAoS *)aligned64_alloc(n * sizeof(SphereAoS));
    float *out_r = (float *)aligned64_alloc((n + CANARY) * sizeof(float));
    float *out_ru = (float *)aligned64_alloc(n * sizeof(float));
    float *out_cs = (float *)aligned64_alloc(n * sizeof(float));

    for (size_t i = 0; i < n; i++) {
        float cx = (float)(i & 255) * 0.1f - 12.0f;
        float cy = (float)((i >> 8) & 255) * 0.1f - 12.0f;
        float cz = 15.0f + (float)(i & 15) * 0.5f;
        float r2 = 4.0f;
        cols[0][i] = init_ro[0][i] = sp_aos[i].cx = cx;
        cols[1][i] = init_ro[1][i] = sp_aos[i].cy = cy;
        cols[2][i] = init_ro[2][i] = sp_aos[i].cz = cz;
        cols[3][i] = init_ro[3][i] = sp_aos[i].r2 = r2;
    }
    for (size_t k = 0; k < CANARY; k++) {
        out_r[n + k] = CANARY_VAL;
        for (int c = 0; c < 4; c++) cols[c][n + k] = CANARY_VAL;
    }

    raisin_b5_ray_sphere_batch(n, 0.267261f, 0.534522f, 0.801784f, cols, n, out_r, n);
    rust_b5_ray_sphere_aos(n, 0.267261f, 0.534522f, 0.801784f, sp_aos, out_ru);
    c_b5_ray_sphere_soa(n, 0.267261f, 0.534522f, 0.801784f, cols[0], cols[1], cols[2], cols[3], out_cs);

    for (size_t i = 0; i < n; i++) {
        if (!check_f32_close("B5(rust)", i, out_r[i], out_ru[i], 1e-3, out_max_err)) return 0;
        if (!check_f32_close("B5(csoa)", i, out_r[i], out_cs[i], 1e-3, out_max_err)) return 0;
        for (int c = 0; c < 4; c++) {
            if (!check_f32_exact_bits("B5.untouched", i, cols[c][i], init_ro[c][i])) return 0;
        }
    }
    for (size_t k = 0; k < CANARY; k++) {
        if (!check_f32_exact_bits("B5.canary", n + k, out_r[n + k], CANARY_VAL)) return 0;
    }
    for (int c = 0; c < 4; c++) { free(cols[c]); free(init_ro[c]); }
    free(sp_aos); free(out_r); free(out_ru); free(out_cs);
    return 1;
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
        double max_err = 0.0;
        // P1-03: Check non-power-of-two tail lengths (513, 65537) + 65536 with !isfinite, untouched columns, and canaries!
        if (!verify_b2_size(513, dt, &max_err) ||
            !verify_b2_size(65536, dt, &max_err) ||
            !verify_b2_size(65537, dt, &max_err)) {
            return 1;
        }

        float *cols[7], *csoa_cols[7];
        for (int c = 0; c < 7; c++) {
            cols[c] = (float *)aligned64_alloc(N * sizeof(float));
            csoa_cols[c] = (float *)aligned64_alloc(N * sizeof(float));
        }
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

        double t_raisin[TRIALS], t_rust_aos[TRIALS], t_c_aos[TRIALS], t_c_soa[TRIALS];
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
                // ABBA forward order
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
            } else {
                // BAAB reversed order
                double s0 = now_us();
                for (int st = 0; st < STEPS; st++) c_b2_physics_soa(N, dt, csoa_cols[0], csoa_cols[1], csoa_cols[2], csoa_cols[3], csoa_cols[4], csoa_cols[5]);
                t_c_soa[t] = now_us() - s0;

                s0 = now_us();
                for (int st = 0; st < STEPS; st++) c_b2_physics_aos(N, dt, aos_c);
                t_c_aos[t] = now_us() - s0;

                s0 = now_us();
                for (int st = 0; st < STEPS; st++) rust_b2_physics_aos(N, dt, aos_rust);
                t_rust_aos[t] = now_us() - s0;

                s0 = now_us();
                for (int st = 0; st < STEPS; st++) raisin_b2_physics_step(N, dt, cols, N);
                t_raisin[t] = now_us() - s0;
            }
        }
        double m_r = median(t_raisin, TRIALS), m_ra = median(t_rust_aos, TRIALS), m_ca = median(t_c_aos, TRIALS), m_cs = median(t_c_soa, TRIALS);
        double total_bytes = (double)N * 36.0 * STEPS;
        double bw_raisin = (total_bytes / (m_r * 1e-6)) / 1e9;
        double ai = 6.0 / 36.0;
        printf("  \"b2_physics\": {\"parity_max_err\": %.2e, \"parity_sizes_checked\": [513, 65536, 65537], \"abba_interleaved\": true, \"raisin_us\": %.2f, \"rust_aos_us\": %.2f, \"c_aos_us\": %.2f, \"c_soa_us\": %.2f, \"raisin_bw_gbs\": %.2f, \"arith_intensity\": %.4f}%s\n",
               max_err, m_r, m_ra, m_ca, m_cs, bw_raisin, ai, strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B3: CRC32C Checksum (4 KiB fresh & 4 MiB warm) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b3") == 0) {
        const size_t NW_4K = 512;          // 4 KiB
        const size_t NW_4M = 524288;       // 4 MiB
        uint64_t *buf = (uint64_t *)aligned64_alloc(NW_4M * sizeof(uint64_t));
        for (size_t i = 0; i < NW_4M; i++) buf[i] = 0x9e3779b97f4a7c15ULL * (i + 1);

        // P1-03: Check bit-exact parity across 4 KiB, odd remainder tails (513, 65537, 131075), AND full 4 MiB!
        const size_t check_lens[] = { 0, 1, 3, 7, 191, 192, 193, NW_4K, 513, 65537, 131075, NW_4M };
        uint32_t p_r_4k = 0, p_r_4m = 0;
        for (size_t ci = 0; ci < sizeof(check_lens) / sizeof(check_lens[0]); ci++) {
            size_t len = check_lens[ci];
            uint32_t pr = raisin_b3_crc32c_u64(len, buf, len);
            uint32_t pru = rust_b3_crc32c_sw(len, buf);
            uint32_t pc = c_b3_crc32c_hw(len, buf);
            if (pr != pru || pr != pc) {
                fprintf(stderr, "B3 PARITY FAIL len=%zu raisin=%08x rust=%08x c=%08x\n", len, pr, pru, pc);
                return 1;
            }
            if (len == NW_4K) p_r_4k = pr;
            if (len == NW_4M) p_r_4m = pr;
        }

        typedef uint32_t (*libdef_crc_fn)(uint32_t, const void *, size_t);
        libdef_crc_fn fn_libdef = NULL;
        void *h_def = dlopen("libdeflate.so.0", RTLD_LAZY);
        if (h_def) fn_libdef = (libdef_crc_fn)dlsym(h_def, "libdeflate_crc32");

        double t_r4k[TRIALS], t_ru4k[TRIALS], t_c4k[TRIALS], t_ld4k[TRIALS];
        double t_r4m[TRIALS], t_ru4m[TRIALS], t_c4m[TRIALS], t_ld4m[TRIALS];
        volatile uint32_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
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
            } else {
                if (fn_libdef) { double s0 = now_us(); sink ^= fn_libdef(0, buf, NW_4M * 8); t_ld4m[t] = now_us() - s0; }
                else { t_ld4m[t] = -1.0; }
                double s0 = now_us(); sink ^= c_b3_crc32c_hw(NW_4M, buf); t_c4m[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b3_crc32c_sw(NW_4M, buf); t_ru4m[t] = now_us() - s0;
                s0 = now_us(); sink ^= raisin_b3_crc32c_u64(NW_4M, buf, NW_4M); t_r4m[t] = now_us() - s0;

                if (fn_libdef) {
                    s0 = now_us();
                    for (int k = 0; k < 256; k++) sink ^= fn_libdef(0, buf + (k * 512), NW_4K * 8);
                    t_ld4k[t] = (now_us() - s0) / 256.0;
                } else { t_ld4k[t] = -1.0; }

                s0 = now_us();
                for (int k = 0; k < 256; k++) sink ^= c_b3_crc32c_hw(NW_4K, buf + (k * 512));
                t_c4k[t] = (now_us() - s0) / 256.0;

                s0 = now_us();
                for (int k = 0; k < 256; k++) sink ^= rust_b3_crc32c_sw(NW_4K, buf + (k * 512));
                t_ru4k[t] = (now_us() - s0) / 256.0;

                s0 = now_us();
                for (int k = 0; k < 256; k++) sink ^= raisin_b3_crc32c_u64(NW_4K, buf + (k * 512), NW_4K);
                t_r4k[t] = (now_us() - s0) / 256.0;
            }
        }
        (void)sink;
        double mr4m = median(t_r4m, TRIALS);
        double bw4m = ((double)(NW_4M * 8) / (mr4m * 1e-6)) / 1e9;
        printf("  \"b3_checksum\": {\"crc32c_hex\": \"%08x\", \"crc32c_4m_hex\": \"%08x\", \"parity_sizes_checked\": [0, 1, 3, 7, 191, 192, 193, 512, 513, 65537, 131075, 524288], \"abba_interleaved\": true, \"raisin_4k_us\": %.3f, \"rust_sw_4k_us\": %.3f, \"c_hw_4k_us\": %.3f, \"libdeflate_4k_us\": %.3f, \"raisin_4m_us\": %.2f, \"rust_sw_4m_us\": %.2f, \"c_hw_4m_us\": %.2f, \"libdeflate_4m_us\": %.2f, \"raisin_4m_bw_gbs\": %.2f}%s\n",
               p_r_4k, p_r_4m, median(t_r4k, TRIALS), median(t_ru4k, TRIALS), median(t_c4k, TRIALS), median(t_ld4k, TRIALS),
               mr4m, median(t_ru4m, TRIALS), median(t_c4m, TRIALS), median(t_ld4m, TRIALS), bw4m,
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B4: Fresh 4 KiB Zero-Alloc Arena vs Per-Call Alloc ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b4") == 0) {
        const size_t N = 1024; // 4 KiB of u32
        const size_t CANARY = 16;
        const uint32_t CANARY_U32 = 0xCAFEBABEu;
        uint32_t *src = (uint32_t *)aligned64_alloc((N + CANARY) * sizeof(uint32_t));
        uint32_t *dst_r = (uint32_t *)aligned64_alloc((N + CANARY) * sizeof(uint32_t));
        uint32_t *dst_ru = (uint32_t *)aligned64_alloc((N + CANARY) * sizeof(uint32_t));
        uint32_t *dst_cm = (uint32_t *)aligned64_alloc((N + CANARY) * sizeof(uint32_t));
        uint32_t *dst_ca = (uint32_t *)aligned64_alloc((N + CANARY) * sizeof(uint32_t));
        uint32_t *c_tmp = (uint32_t *)aligned64_alloc((N + CANARY) * sizeof(uint32_t));
        RaisinArena arena = { (uint8_t *)aligned64_alloc(65536), 0, 65536 };
        for (size_t i = 0; i < N; i++) src[i] = (uint32_t)(i * 2654435761u + 7u);

        // P1-03: Check parity on odd size 513 AND full 1024, plus arena cursor reset & dst canary tail!
        const size_t b4_lens[] = { 513, N };
        uint32_t hr = 0;
        for (size_t ci = 0; ci < 2; ci++) {
            size_t len = b4_lens[ci];
            for (size_t k = 0; k < CANARY; k++) dst_r[len + k] = CANARY_U32;
            hr = raisin_b4_arena_transform(len, src, len, dst_r, len, &arena);
            uint32_t hru = rust_b4_vec_alloc_transform(len, src, dst_ru);
            uint32_t hcm = c_b4_malloc_transform(len, src, dst_cm);
            uint32_t hca = c_b4_arena_transform(len, src, dst_ca, c_tmp);
            if (hr != hru || hr != hcm || hr != hca ||
                memcmp(dst_r, dst_ru, len * 4) != 0 ||
                memcmp(dst_r, dst_ca, len * 4) != 0 ||
                arena.cursor != 0) {
                fprintf(stderr, "B4 PARITY FAIL len=%zu hr=%08x hru=%08x hcm=%08x cursor=%llu\n",
                        len, hr, hru, hcm, (unsigned long long)arena.cursor);
                return 1;
            }
            for (size_t k = 0; k < CANARY; k++) {
                if (dst_r[len + k] != CANARY_U32) {
                    fprintf(stderr, "B4 CANARY CORRUPT len=%zu off=%zu got=%08x\n", len, k, dst_r[len + k]);
                    return 1;
                }
            }
        }

        double t_r[TRIALS], t_ru[TRIALS], t_cm[TRIALS], t_ca[TRIALS];
        volatile uint32_t sink = 0;
        const int ITERS = 512;
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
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
            } else {
                double s0 = now_us();
                for (int k = 0; k < ITERS; k++) sink ^= c_b4_arena_transform(N, src, dst_ca, c_tmp);
                t_ca[t] = (now_us() - s0) / ITERS;

                s0 = now_us();
                for (int k = 0; k < ITERS; k++) sink ^= c_b4_malloc_transform(N, src, dst_cm);
                t_cm[t] = (now_us() - s0) / ITERS;

                s0 = now_us();
                for (int k = 0; k < ITERS; k++) sink ^= rust_b4_vec_alloc_transform(N, src, dst_ru);
                t_ru[t] = (now_us() - s0) / ITERS;

                s0 = now_us();
                for (int k = 0; k < ITERS; k++) sink ^= raisin_b4_arena_transform(N, src, N, dst_r, N, &arena);
                t_r[t] = (now_us() - s0) / ITERS;
            }
        }
        (void)sink;
        printf("  \"b4_arena_4k\": {\"hash_hex\": \"%08x\", \"parity_sizes_checked\": [513, 1024], \"abba_interleaved\": true, \"raisin_arena_us\": %.3f, \"rust_alloc_us\": %.3f, \"c_malloc_us\": %.3f, \"c_arena_us\": %.3f}%s\n",
               hr, median(t_r, TRIALS), median(t_ru, TRIALS), median(t_cm, TRIALS), median(t_ca, TRIALS),
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B5: Ray-Sphere Packet Intersection (65,536 spheres x 32 rays) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b5") == 0) {
        const size_t N = 65536;
        const int RAYS = 32;
        double max_err = 0.0;
        // P1-03: Check !isfinite + full outputs + untouched inputs + canaries on 513, 65536, 65537!
        if (!verify_b5_size(513, &max_err) ||
            !verify_b5_size(65536, &max_err) ||
            !verify_b5_size(65537, &max_err)) {
            return 1;
        }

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

        double t_r[TRIALS], t_ru[TRIALS], t_ca[TRIALS], t_cs[TRIALS];
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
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
            } else {
                double s0 = now_us();
                for (int r = 0; r < RAYS; r++) c_b5_ray_sphere_soa(N, 0.26f + r * 0.001f, 0.53f, 0.80f, cols[0], cols[1], cols[2], cols[3], out_cs);
                t_cs[t] = now_us() - s0;

                s0 = now_us();
                for (int r = 0; r < RAYS; r++) c_b5_ray_sphere_aos(N, 0.26f + r * 0.001f, 0.53f, 0.80f, sp_aos, out_ca);
                t_ca[t] = now_us() - s0;

                s0 = now_us();
                for (int r = 0; r < RAYS; r++) rust_b5_ray_sphere_aos(N, 0.26f + r * 0.001f, 0.53f, 0.80f, sp_aos, out_ru);
                t_ru[t] = now_us() - s0;

                s0 = now_us();
                for (int r = 0; r < RAYS; r++) raisin_b5_ray_sphere_batch(N, 0.26f + r * 0.001f, 0.53f, 0.80f, cols, N, out_r, N);
                t_r[t] = now_us() - s0;
            }
        }
        double mr = median(t_r, TRIALS);
        double bw = ((double)N * 20.0 * RAYS / (mr * 1e-6)) / 1e9;
        printf("  \"b5_raytrace\": {\"parity_max_err\": %.2e, \"parity_sizes_checked\": [513, 65536, 65537], \"abba_interleaved\": true, \"raisin_us\": %.2f, \"rust_aos_us\": %.2f, \"c_aos_us\": %.2f, \"c_soa_us\": %.2f, \"raisin_bw_gbs\": %.2f, \"arith_intensity\": 0.6500}%s\n",
               max_err, mr, median(t_ru, TRIALS), median(t_ca, TRIALS), median(t_cs, TRIALS), bw,
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B6: Bytecode Expression Stream Evaluator (131,072 ops) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b6") == 0) {
        const size_t N = 131072;
        const size_t MAXN = 131075;
        uint32_t *ops = (uint32_t *)aligned64_alloc(MAXN * sizeof(uint32_t));
        uint64_t *vals = (uint64_t *)aligned64_alloc(MAXN * sizeof(uint64_t));
        for (size_t i = 0; i < MAXN; i++) {
            ops[i] = (uint32_t)((i * 7 + 3) & 3);
            vals[i] = 0x517cc1b727220a95ULL ^ (i * 1315423911ULL);
        }
        const size_t b6_lens[] = { 513, N, MAXN };
        uint64_t ar_main = 0;
        for (size_t ci = 0; ci < 3; ci++) {
            size_t len = b6_lens[ci];
            uint64_t ar = raisin_b6_expr_eval(len, ops, len, vals, len);
            uint64_t aru = rust_b6_expr_eval(len, ops, vals);
            uint64_t ac = c_b6_expr_eval(len, ops, vals);
            if (ar != aru || ar != ac) {
                fprintf(stderr, "B6 PARITY FAIL len=%zu r=%llx ru=%llx c=%llx\n",
                        len, (unsigned long long)ar, (unsigned long long)aru, (unsigned long long)ac);
                return 1;
            }
            if (len == N) ar_main = ar;
        }
        double t_r[TRIALS], t_ru[TRIALS], t_c[TRIALS];
        volatile uint64_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
                double s0 = now_us(); sink ^= raisin_b6_expr_eval(N, ops, N, vals, N); t_r[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b6_expr_eval(N, ops, vals); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= c_b6_expr_eval(N, ops, vals); t_c[t] = now_us() - s0;
            } else {
                double s0 = now_us(); sink ^= c_b6_expr_eval(N, ops, vals); t_c[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b6_expr_eval(N, ops, vals); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= raisin_b6_expr_eval(N, ops, N, vals, N); t_r[t] = now_us() - s0;
            }
        }
        (void)sink;
        printf("  \"b6_exprc\": {\"acc_hex\": \"%016llx\", \"parity_sizes_checked\": [513, 131072, 131075], \"abba_interleaved\": true, \"raisin_us\": %.2f, \"rust_us\": %.2f, \"c_us\": %.2f}%s\n",
               (unsigned long long)ar_main, median(t_r, TRIALS), median(t_ru, TRIALS), median(t_c, TRIALS),
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B6-Rand: Unpredictable LFSR Opcodes (131,072 ops) ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b6_rand") == 0) {
        const size_t N = 131072;
        uint32_t *ops = (uint32_t *)aligned64_alloc(N * sizeof(uint32_t));
        uint64_t *vals = (uint64_t *)aligned64_alloc(N * sizeof(uint64_t));
        uint32_t lfsr = 0xACE1u;
        for (size_t i = 0; i < N; i++) {
            lfsr = (lfsr >> 1) ^ (-(lfsr & 1u) & 0xD0000001u);
            ops[i] = lfsr & 3u;
            vals[i] = 0x9e3779b97f4a7c15ULL ^ (i * 2862933555777941757ULL);
        }
        uint64_t ar = raisin_b6_expr_eval(N, ops, N, vals, N);
        uint64_t aru = rust_b6_expr_eval(N, ops, vals);
        uint64_t ac = c_b6_expr_eval(N, ops, vals);
        if (ar != aru || ar != ac) {
            fprintf(stderr, "B6-RAND PARITY FAIL r=%llx ru=%llx c=%llx\n",
                    (unsigned long long)ar, (unsigned long long)aru, (unsigned long long)ac);
            return 1;
        }
        double t_r[TRIALS], t_ru[TRIALS], t_c[TRIALS];
        volatile uint64_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
                double s0 = now_us(); sink ^= raisin_b6_expr_eval(N, ops, N, vals, N); t_r[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b6_expr_eval(N, ops, vals); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= c_b6_expr_eval(N, ops, vals); t_c[t] = now_us() - s0;
            } else {
                double s0 = now_us(); sink ^= c_b6_expr_eval(N, ops, vals); t_c[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b6_expr_eval(N, ops, vals); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= raisin_b6_expr_eval(N, ops, N, vals, N); t_r[t] = now_us() - s0;
            }
        }
        (void)sink;
        printf("  \"b6_exprc_rand\": {\"acc_hex\": \"%016llx\", \"abba_interleaved\": true, \"raisin_us\": %.2f, \"rust_us\": %.2f, \"c_us\": %.2f}%s\n",
               (unsigned long long)ar, median(t_r, TRIALS), median(t_ru, TRIALS), median(t_c, TRIALS),
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B8: 4 MiB JSON Structural Scanner ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b8") == 0) {
        const size_t N = 4 * 1024 * 1024;
        uint8_t *buf = (uint8_t *)aligned64_alloc(N + 64);
        const char *tpl = "{\"id\":12345,\"tag\":\"raisin\\\\v03\",\"vals\":[1,20,300,4000],\"ok\":true},";
        size_t tlen = strlen(tpl);
        size_t pos = 0;
        buf[pos++] = '[';
        while (pos + tlen + 2 < N) {
            memcpy(buf + pos, tpl, tlen);
            pos += tlen;
        }
        while (pos + 1 < N) buf[pos++] = ' ';
        buf[pos++] = ']';

        const size_t b8_lens[] = { 513, 65537, N };
        uint64_t ar_main = 0;
        for (size_t ci = 0; ci < 3; ci++) {
            size_t len = b8_lens[ci];
            uint64_t ar = raisin_b8_json_scan(len, buf, len);
            uint64_t aru = rust_b8_json_scan(len, buf);
            uint64_t ac = c_b8_json_scan(len, buf);
            if (ar != aru || ar != ac) {
                fprintf(stderr, "B8 PARITY FAIL len=%zu r=%llx ru=%llx c=%llx\n",
                        len, (unsigned long long)ar, (unsigned long long)aru, (unsigned long long)ac);
                return 1;
            }
            if (len == N) ar_main = ar;
        }
        double t_r[TRIALS], t_ru[TRIALS], t_c[TRIALS];
        volatile uint64_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
                double s0 = now_us(); sink ^= raisin_b8_json_scan(N, buf, N); t_r[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b8_json_scan(N, buf); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= c_b8_json_scan(N, buf); t_c[t] = now_us() - s0;
            } else {
                double s0 = now_us(); sink ^= c_b8_json_scan(N, buf); t_c[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b8_json_scan(N, buf); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= raisin_b8_json_scan(N, buf, N); t_r[t] = now_us() - s0;
            }
        }
        (void)sink;
        double mr = median(t_r, TRIALS);
        double bw = ((double)N / (mr * 1e-6)) / 1e9;
        printf("  \"b8_json_scan\": {\"digest_hex\": \"%016llx\", \"parity_sizes_checked\": [513, 65537, 4194304], \"abba_interleaved\": true, \"raisin_us\": %.2f, \"rust_us\": %.2f, \"c_us\": %.2f, \"raisin_bw_gbs\": %.2f}%s\n",
               (unsigned long long)ar_main, mr, median(t_ru, TRIALS), median(t_c, TRIALS), bw,
               strcmp(only, "all") == 0 ? "," : "");
    }

    // ==================== B9: 262,144-Entry Open-Addressing FNV-1a HashMap ====================
    if (strcmp(only, "all") == 0 || strcmp(only, "b9") == 0) {
        const size_t N = 262144;
        const uint64_t CAP = 524288;
        const uint64_t MASK = CAP - 1;
        const size_t TBL_WORDS = (size_t)(CAP * 2);
        uint64_t *keys = (uint64_t *)aligned64_alloc(N * sizeof(uint64_t));
        uint64_t *tbl_r = (uint64_t *)aligned64_alloc(TBL_WORDS * sizeof(uint64_t));
        uint64_t *tbl_ru = (uint64_t *)aligned64_alloc(TBL_WORDS * sizeof(uint64_t));
        uint64_t *tbl_c = (uint64_t *)aligned64_alloc(TBL_WORDS * sizeof(uint64_t));
        for (size_t i = 0; i < N; i++) {
            uint64_t k = (uint64_t)(i + 1) * 0x9e3779b97f4a7c15ULL;
            if (k == 0) k = 1;
            keys[i] = k;
        }
        uint64_t ar = raisin_b9_hashmap_bench(N, keys, N, tbl_r, TBL_WORDS, MASK);
        uint64_t aru = rust_b9_hashmap_bench(N, keys, tbl_ru, MASK);
        uint64_t ac = c_b9_hashmap_bench(N, keys, tbl_c, MASK);
        if (ar != aru || ar != ac || memcmp(tbl_r, tbl_c, TBL_WORDS * sizeof(uint64_t)) != 0) {
            fprintf(stderr, "B9 PARITY FAIL r=%llx ru=%llx c=%llx\n",
                    (unsigned long long)ar, (unsigned long long)aru, (unsigned long long)ac);
            return 1;
        }
        double t_r[TRIALS], t_ru[TRIALS], t_c[TRIALS];
        volatile uint64_t sink = 0;
        for (int t = 0; t < TRIALS; t++) {
            if ((t & 1) == 0) {
                double s0 = now_us(); sink ^= raisin_b9_hashmap_bench(N, keys, N, tbl_r, TBL_WORDS, MASK); t_r[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b9_hashmap_bench(N, keys, tbl_ru, MASK); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= c_b9_hashmap_bench(N, keys, tbl_c, MASK); t_c[t] = now_us() - s0;
            } else {
                double s0 = now_us(); sink ^= c_b9_hashmap_bench(N, keys, tbl_c, MASK); t_c[t] = now_us() - s0;
                s0 = now_us(); sink ^= rust_b9_hashmap_bench(N, keys, tbl_ru, MASK); t_ru[t] = now_us() - s0;
                s0 = now_us(); sink ^= raisin_b9_hashmap_bench(N, keys, N, tbl_r, TBL_WORDS, MASK); t_r[t] = now_us() - s0;
            }
        }
        (void)sink;
        printf("  \"b9_hashmap\": {\"acc_hex\": \"%016llx\", \"entries\": %zu, \"abba_interleaved\": true, \"raisin_us\": %.2f, \"rust_us\": %.2f, \"c_us\": %.2f}\n",
               (unsigned long long)ar, N, median(t_r, TRIALS), median(t_ru, TRIALS), median(t_c, TRIALS));
    }

    printf("}\n");
    return 0;
}
