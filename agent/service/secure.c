/* The endpoint, server name, ALPN and trust anchors are image policy.
 * Only this service uses the TCP callbacks. The controller supplies none of them. */
#include "secure.h"
#include "client_profile.h"
#include "trust.h"
#include "../lib/ulib.h"
#include "net.h"
#include "mbedtls/ssl.h"
#include "mbedtls/memory_buffer_alloc.h"
#include "mbedtls/platform_util.h"
#include "psa/crypto.h"
#include <time.h>

/* The three words live in a read-only part of the fixed-address service ELF.
 * The first six bytes are reserved for the MAC supplied by the kernel.
 * A full-width load keeps zero-valued profile words out of the instruction
 * stream, with one encoding for every destination. */
union socket_profile {
    struct net_cfg cfg;
    uint64_t word[3];
};
_Static_assert(sizeof(struct net_cfg) == 24, "network configuration ABI");
static const union socket_profile provider_network __asm__(".Lprovider_network")
    __attribute__((used, section(".service_network"), aligned(8))) = { .cfg = PROVIDER_NETWORK };

static inline uint64_t profile_word(unsigned index) {
    uint64_t value;
    __asm__("movabsq %c1, %0" : "=a"(value) : "i"(&provider_network.word[index]));
    return value;
}

static const char *alpn[] = {"http/1.1", NULL};
static _Alignas(16) unsigned char arena[1024 * 1024];
static mbedtls_ssl_context stream;
static mbedtls_ssl_config config;
static mbedtls_x509_crt roots;
static int started, connected, verified;
/* Leave room to round a receive wait up to the next millisecond, even
 * at the end of the monotonic clock's range. This limit is independent
 * of when the job or a connection began. */
#define ROUND_UP_NS 999999ULL
#define HANDSHAKE_NS 30000000000ULL
#define EXCHANGE_NS 120000000000ULL
static uint64_t deadline, clock_max;

int secure_available(void) {
    uint64_t now = now_ns();
    return now && now < deadline && now < clock_max;
}

int secure_begin_turn(void) {
    uint64_t now = now_ns();
    if (!verified || !now || now >= clock_max || now > UINT64_MAX - EXCHANGE_NS) return 0;
    deadline = now + EXCHANGE_NS;
    return 1;
}

static int send_block(void *ctx, const uint8_t *data, size_t n) {
    (void)ctx;
    if (!secure_available()) return MBEDTLS_ERR_SSL_TIMEOUT;
    long written = xport_send(data, n);
    return written > 0 && (size_t)written <= n ? (int)written : MBEDTLS_ERR_SSL_INTERNAL_ERROR;
}

static int receive_block(void *ctx, uint8_t *out, size_t n) {
    (void)ctx;
    uint64_t now = now_ns(), end = deadline < clock_max ? deadline : clock_max;
    if (!now || now >= end) return MBEDTLS_ERR_SSL_TIMEOUT;
    long got = xport_recv(out, n, (end - now + ROUND_UP_NS) / 1000000);
    return got >= 0 && (size_t)got <= n ? (int)got : MBEDTLS_ERR_SSL_TIMEOUT;
}

static int fill(void *unused, unsigned char *p, size_t n) {
    (void)unused;
    return psa_generate_random(p, n) == PSA_SUCCESS ? 0 : MBEDTLS_ERR_SSL_NO_RNG;
}

int secure_start(const uint8_t mac[6]) {
    uint64_t now = now_ns();
    if (started || !now || time(NULL) < 0 ||
        now > UINT64_MAX - ROUND_UP_NS - HANDSHAKE_NS) return 0;
    if (clock_max) {
        if (now >= clock_max) return 0;
    } else {
        /* Load UINT64_MAX - ROUND_UP_NS with two instructions of fixed size. */
        __asm__("movabsq %1, %0\n\tnotq %0" : "=a"(clock_max) : "i"(ROUND_UP_NS));
    }
    started = 1;
    deadline = now + HANDSHAKE_NS;
    mbedtls_memory_buffer_alloc_init(arena, sizeof(arena));
    mbedtls_ssl_init(&stream);
    mbedtls_ssl_config_init(&config);
    mbedtls_x509_crt_init(&roots);
    if (psa_crypto_init() != PSA_SUCCESS ||
        mbedtls_ssl_config_defaults(&config, MBEDTLS_SSL_IS_CLIENT,
            MBEDTLS_SSL_TRANSPORT_STREAM, MBEDTLS_SSL_PRESET_DEFAULT)) return 0;
    for (size_t i = 0; i < sizeof(anchors) / sizeof(anchors[0]); ++i) {
        if (mbedtls_x509_crt_parse_der_nocopy(&roots, anchors[i].data, anchors[i].size)) return 0;
    }
    mbedtls_ssl_conf_min_tls_version(&config, MBEDTLS_SSL_VERSION_TLS1_3);
    mbedtls_ssl_conf_max_tls_version(&config, MBEDTLS_SSL_VERSION_TLS1_3);
    mbedtls_ssl_conf_authmode(&config, MBEDTLS_SSL_VERIFY_REQUIRED);
    mbedtls_ssl_conf_ca_chain(&config, &roots, NULL);
    mbedtls_ssl_conf_rng(&config, fill, NULL);
    if (mbedtls_ssl_conf_alpn_protocols(&config, alpn) || mbedtls_ssl_setup(&stream, &config) ||
        mbedtls_ssl_set_hostname(&stream, PROVIDER_HOST)) return 0;
    mbedtls_ssl_set_bio(&stream, NULL, send_block, receive_block, NULL);
    union socket_profile destination;
    destination.word[2] = profile_word(2);
    destination.word[1] = profile_word(1);
    destination.word[0] = profile_word(0);
    memcpy(destination.cfg.mac, mac, sizeof(destination.cfg.mac));
    net_setup(&destination.cfg);
    if (net_connect(10000) != 0) return 0;
    connected = 1;
    if (mbedtls_ssl_handshake(&stream) || !secure_available() ||
        mbedtls_ssl_get_version_number(&stream) != MBEDTLS_SSL_VERSION_TLS1_3 ||
        mbedtls_ssl_get_verify_result(&stream) != 0 || !mbedtls_ssl_get_peer_cert(&stream))
        return 0;
    const char *negotiated = mbedtls_ssl_get_alpn_protocol(&stream);
    if (!negotiated || strcmp(negotiated, "http/1.1")) return 0;
    verified = 1;
    return 1;
}

int secure_send(const void *p, size_t n) {
    const unsigned char *bytes = p;
    if (!verified) return 0;
    while (n) {
        if (!secure_available()) return 0;
        size_t part = n < 16384 ? n : 16384;
        int sent = mbedtls_ssl_write(&stream, bytes, part);
        if (sent <= 0 || (size_t)sent > part) return 0;
        bytes += sent;
        n -= (size_t)sent;
    }
    return 1;
}

int secure_read(uint8_t *out, size_t n) {
    if (!verified || !secure_available()) return -1;
    int count = mbedtls_ssl_read(&stream, out, n);
    return count > 0 && (size_t)count <= n && secure_available() ? count : -1;
}

void secure_finish(void) {
    if (!started) return;
    if (verified && secure_available()) (void)mbedtls_ssl_close_notify(&stream);
    verified = 0;
    if (connected) net_close();
    connected = 0;
    mbedtls_ssl_free(&stream);
    mbedtls_ssl_config_free(&config);
    mbedtls_x509_crt_free(&roots);
    mbedtls_psa_crypto_free();
    mbedtls_memory_buffer_alloc_free();
    mbedtls_platform_zeroize(arena, sizeof(arena));
    started = 0;
}
