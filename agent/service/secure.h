#ifndef JOB_SECURE_H
#define JOB_SECURE_H
#include <stdint.h>
#include <stddef.h>

/* One authenticated TLS connection per request. No early data or fallback. */
int secure_available(void);
int secure_start(const uint8_t mac[6]);
int secure_begin_turn(void);
int secure_send(const void *p, size_t n);
int secure_read(uint8_t *out, size_t capacity);
void secure_finish(void);
#endif
