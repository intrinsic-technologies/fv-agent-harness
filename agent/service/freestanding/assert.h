#include <stdlib.h>
/* A check failure has no user-visible diagnostic. */
#define assert(condition) ((condition) ? (void)0 : exit(EXIT_FAILURE))
#define static_assert _Static_assert
