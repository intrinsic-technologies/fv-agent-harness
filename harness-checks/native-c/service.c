/* Offline peer of the real controller. Expose the last complete request
 * to QEMU at exit. The service never knows a tool's expected output. */
#include "common/pipe.h"
#include "replies.h"

uint8_t request[CORE_REQUEST_MAX];
volatile unsigned request_size;

int main(void) {
    for (unsigned pos = 0; pos < sizeof(replies);) {
        uint8_t h[CORE_HEADER];
        if (move_bytes(CORE_NET_READ_FD, h, sizeof(h)) != 1 || h[0] != CORE_REQUEST)
            return 1;
        unsigned n = decode_size(h + 1);
        if (!n || n > sizeof(request) || move_bytes(CORE_NET_READ_FD, request, n) != 1)
            return 2;
        request_size = n;

        unsigned left = sizeof(replies) - pos;
        if (left < CORE_HEADER || replies[pos] != CORE_REPLY) return 3;
        unsigned size = decode_size(replies + pos + 1);
        if (size > left - CORE_HEADER ||
            move_bytes(CORE_NET_WRITE_FD, replies + pos, CORE_HEADER + size) != 1)
            return 4;
        pos += CORE_HEADER + size;
    }
    return 0;
}
