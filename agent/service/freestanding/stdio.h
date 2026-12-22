#ifndef JOB_STDIO_H
#define JOB_STDIO_H
#include <stddef.h>
#include <stdarg.h>
/* Required by unlinked formatting helpers. No stdio implementation in the image. */
int snprintf(char *dst, size_t space, const char *format, ...);
int vsnprintf(char *dst, size_t space, const char *format, va_list args);
#endif
