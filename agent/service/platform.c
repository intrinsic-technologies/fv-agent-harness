/* The guest has no libc, filesystem, OS entropy files, signals or timezone.
 * A trusted fresh kernel seed and launch epoch are prerequisites. */
#include "mbedtls/platform_util.h"
#include "psa/crypto.h"
#include "../lib/sys.h"
#include "../lib/ulib.h"
#include <time.h>
#include <stdlib.h>

_Noreturn void exit(int status) { k_exit_group(status ? 1 : 0); }

void *memchr(const void *s, int value, size_t length) {
    const uint8_t *p = s;
    for (size_t i = 0; i < length; ++i)
        if (p[i] == (uint8_t)value) return (void *)(p + i);
    return NULL;
}

time_t time(time_t *out) {
    struct k_timespec ts;
    time_t now = -1;
    if (k_clock_gettime(CLOCK_REALTIME, &ts) == 0 &&
        ts.tv_sec >= 1735689600 && ts.tv_sec < 4102444800ULL && ts.tv_nsec < 1000000000)
        now = (time_t)ts.tv_sec;
    if (out) *out = now;
    return now;
}

mbedtls_ms_time_t mbedtls_ms_time(void) { return (mbedtls_ms_time_t)(now_ns() / 1000000); }

static int leap(int year) {
    return !(year % 4) && (year % 100 || !(year % 400));
}

struct tm *mbedtls_platform_gmtime_r(const time_t *input, struct tm *out) {
    static const unsigned char days[] = {31,28,31,30,31,30,31,31,30,31,30,31};
    if (!input || !out || *input < 0 || *input >= 4102444800LL) return NULL;
    int day = (int)(*input / 86400);
    int year = 1970, month = 0;
    out->tm_wday = (day + 4) % 7;
    while (day >= 365 + leap(year)) {
        day -= 365 + leap(year);
        ++year;
    }
    out->tm_yday = day;
    while (month < 12) {
        int span = days[month] + (month == 1 && leap(year));
        if (day < span) break;
        day -= span;
        ++month;
    }
    out->tm_year = year - 1900;
    out->tm_mon = month;
    out->tm_mday = day + 1;
    out->tm_hour = (int)(*input / 3600 % 24);
    out->tm_min = (int)(*input / 60 % 60);
    out->tm_sec = (int)(*input % 60);
    out->tm_isdst = 0;
    return out;
}

psa_status_t mbedtls_psa_external_get_random(mbedtls_psa_external_random_context_t *ctx,
                                           uint8_t *out, size_t size, size_t *used) {
    (void)ctx;
    *used = 0;
    while (*used < size) {
        size_t want = size - *used;
        if (want > MAX_IO_CHUNK) want = MAX_IO_CHUNK;
        long got = k_getrandom(out + *used, want, 0);
        if (got <= 0 || (size_t)got > want) {
            mbedtls_platform_zeroize(out, size);
            *used = 0;
            return PSA_ERROR_INSUFFICIENT_ENTROPY;
        }
        *used += (size_t)got;
    }
    return PSA_SUCCESS;
}
