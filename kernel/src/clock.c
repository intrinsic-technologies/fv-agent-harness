/*
 * clock.c: deterministic monotonic clock (RDTSC, the Platform `timestamp` binding) scaled by a
 * fixed TSC rate, plus the boot-injected UTC epoch for CLOCK_REALTIME.
 */
#include "kernel.h"

#define TSC_MHZ_DEFAULT 2900

static uint64_t boot_tsc;
static uint64_t epoch_sec;
static uint64_t tsc_mhz = TSC_MHZ_DEFAULT;

void clock_init(uint64_t epoch) {
    boot_tsc = arch_rdtsc();
    epoch_sec = epoch;
}

void clock_set_tsc_mhz(uint64_t mhz) {
    if (mhz != 0 && mhz < 100000) tsc_mhz = mhz;
}

uint64_t clock_now_ns(void) {
    uint64_t t = arch_rdtsc() - boot_tsc;
    return (t / tsc_mhz) * 1000ULL + ((t % tsc_mhz) * 1000ULL) / tsc_mhz;
}

int64_t sys_clock_gettime(struct proc *p, uint64_t clk, uint64_t uts) {
    if (clk != CLOCK_REALTIME && clk != CLOCK_MONOTONIC) return -EINVAL;
    uint64_t ns = clock_now_ns();
    struct k_timespec ts;
    ts.tv_sec = ns / 1000000000ULL;
    ts.tv_nsec = ns % 1000000000ULL;
    if (clk == CLOCK_REALTIME) ts.tv_sec += epoch_sec;
    return copy_to_user(p, uts, &ts, sizeof(ts));
}
