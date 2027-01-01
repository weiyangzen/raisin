/* SPDX-License-Identifier: LicenseRef-MITNC-1.0 */
/* Native Apple Silicon (`aarch64-apple-darwin`) Mach-O FFI harness for Wave-25 Pi-v3 Usage Ledger (`ARM-004`). */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "../../../verify/artifacts/raisin_slab_kernel_arm64.h"

static void put_u64_le(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (8 * i)) & 0xFFu);
}

int main(int argc, char **argv) {
    const char *tsv_path = (argc > 1) ? argv[1] : "verify/conformance/usage_ledger_pi_v3.tsv";
    FILE *fp = fopen(tsv_path, "r");
    if (!fp) {
        fprintf(stderr, "FAIL: cannot open %s\n", tsv_path);
        return 2;
    }
    char line[1024];
    int checked = 0;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        char label[128];
        unsigned long long r0, r1, r2, r3, r4, exp_rc, e0, e1, e2, e3, e4, e5;
        if (sscanf(line, "%127s\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu",
                   label, &r0, &r1, &r2, &r3, &r4, &exp_rc, &e0, &e1, &e2, &e3, &e4, &e5) != 13) {
            continue;
        }
        uint64_t raw5[5] = { r0, r1, r2, r3, r4 };
        uint64_t out6[6] = { 0 };
        uint64_t rc = raisin_usage_normalize(raw5, 5, out6, 6);
        if (rc != exp_rc || out6[0] != e0 || out6[1] != e1 || out6[2] != e2 ||
            out6[3] != e3 || out6[4] != e4 || out6[5] != e5) {
            fprintf(stderr, "FAIL %s: rc=%llu want=%llu out=[%llu,%llu,%llu,%llu,%llu,%llu]\n",
                    label, (unsigned long long)rc, (unsigned long long)exp_rc,
                    (unsigned long long)out6[0], (unsigned long long)out6[1],
                    (unsigned long long)out6[2], (unsigned long long)out6[3],
                    (unsigned long long)out6[4], (unsigned long long)out6[5]);
            fclose(fp);
            return 1;
        }
        checked++;
    }
    fclose(fp);
    if (checked < 10) {
        fprintf(stderr, "FAIL: checked only %d vectors\n", checked);
        return 3;
    }

    /* Encode + 10,000-turn streaming scan throughput benchmark */
    const char *sid = "sess-arm64-bench";
    const char *cwd = "zenpi";
    const char *prov = "deepseek";
    const char *model = "deepseek-v4.1-flash";
    const char *siso = "2027-01-01T00:00:01.000Z";
    const char *ciso = "2027-01-01T00:00:02.500Z";
    uint8_t req[512];
    memset(req, 0, sizeof(req));
    size_t off = 0;
    uint8_t *blob = req + 128;
    size_t sid_o = off; memcpy(blob + off, sid, strlen(sid)); off += strlen(sid);
    size_t cwd_o = off; memcpy(blob + off, cwd, strlen(cwd)); off += strlen(cwd);
    size_t prov_o = off; memcpy(blob + off, prov, strlen(prov)); off += strlen(prov);
    size_t mod_o = off; memcpy(blob + off, model, strlen(model)); off += strlen(model);
    size_t siso_o = off; memcpy(blob + off, siso, strlen(siso)); off += strlen(siso);
    size_t ciso_o = off; memcpy(blob + off, ciso, strlen(ciso)); off += strlen(ciso);

    put_u64_le(req + 0, 1);
    put_u64_le(req + 8, 1);
    put_u64_le(req + 16, 1798761601000ULL);
    put_u64_le(req + 24, 1798761602500ULL);
    put_u64_le(req + 32, 32768);
    put_u64_le(req + 40, 8192);
    put_u64_le(req + 48, 24576);
    put_u64_le(req + 56, 0);
    put_u64_le(req + 64, 7786);
    put_u64_le(req + 72, ((uint64_t)sid_o << 32) | strlen(sid));
    put_u64_le(req + 80, ((uint64_t)cwd_o << 32) | strlen(cwd));
    put_u64_le(req + 88, ((uint64_t)prov_o << 32) | strlen(prov));
    put_u64_le(req + 96, ((uint64_t)mod_o << 32) | strlen(model));
    put_u64_le(req + 104, ((uint64_t)siso_o << 32) | strlen(siso));
    put_u64_le(req + 112, ((uint64_t)ciso_o << 32) | strlen(ciso));

    uint8_t one_turn[1024];
    uint64_t wlen = raisin_usage_encode_turn(req, 128 + off, one_turn, sizeof(one_turn));
    if (wlen < 200 || wlen >= sizeof(one_turn)) {
        fprintf(stderr, "FAIL: unexpected encoded len=%llu\n", (unsigned long long)wlen);
        return 4;
    }

    const int N = 10000;
    uint8_t *big = (uint8_t *)malloc((size_t)wlen * (size_t)N);
    if (!big) return 5;
    for (int i = 0; i < N; i++) memcpy(big + (size_t)i * (size_t)wlen, one_turn, (size_t)wlen);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t totals[6] = { 0 };
    uint64_t turns = raisin_usage_scan_jsonl(big, (uint64_t)wlen * (uint64_t)N, totals, 6);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    free(big);

    if (turns != (uint64_t)N || totals[1] != 8192ULL * N || totals[2] != 24576ULL * N ||
        totals[3] != 0 || totals[4] != 406ULL * N || totals[5] != 7786ULL * N) {
        fprintf(stderr, "FAIL: 10000-turn scan mismatch turns=%llu\n", (unsigned long long)turns);
        return 6;
    }
    printf("PASS: ARM-004 Mach-O Usage FFI (%d TSV vectors, %d turns scanned in %.2f ms, encoded=%llu B/turn)\n",
           checked, N, ms, (unsigned long long)wlen);
    return 0;
}
