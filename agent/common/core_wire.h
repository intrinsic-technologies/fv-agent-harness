#ifndef CORE_WIRE_H
#define CORE_WIRE_H

/* Host and guest share these definitions. No version byte on the wire. */
#define CORE_VERSION 1
#define CORE_CALL_CAPACITY 4096
#define CORE_REQUEST_BUDGET 33554432
#define CORE_REQUEST_MAX 2097152
#define CORE_REPLY_MAX 1048576
#define CORE_ARGS_MAX 65536
#define CORE_RESULT_MAX 16384
#define CORE_ITEMS_MAX 8
#define CORE_ID_MAX 64
#define CORE_CHUNK 4096
#define CORE_HEADER 5

/* One writer and one reader per pipe. Names describe the data carried. */
#define CORE_REQUEST_FD 1
#define CORE_REPLY_FD 0
#define CORE_COMMAND_FD 3
#define CORE_RESULT_FD 2
#define CORE_NET_READ_FD 0
#define CORE_NET_WRITE_FD 1
#define CORE_TOOLS_READ_FD 0
#define CORE_TOOLS_WRITE_FD 1

#define CORE_REQUEST 0x10
#define CORE_REPLY 0x11
#define CORE_NET_FAILURE 0x12
#define CORE_SUCCESS 0x80
#define CORE_ERROR 0x81
#define CORE_MESSAGE 0x07

/* X(command tag, literal name, space-separated required keys) */
#define CORE_TOOLS(X) \
    X(0, list_dir, "path") \
    X(1, read_file, "path") \
    X(2, write_file, "path content") \
    X(3, stat, "path") \
    X(4, chmod, "path mode") \
    X(5, rename, "from to") \
    X(6, run, "path")

#endif
