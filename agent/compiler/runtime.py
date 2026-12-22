"""Embed the guest link inputs directly in the compiler's read-only data."""
from pathlib import Path

headers = [
    "stdio", "stdlib", "string", "strings", "alloca", "stddef", "stdint",
    "stdbool", "stdarg", "features", "limits", "bits/alltypes", "bits/stdint",
    "bits/limits",
]
files = [Path("runtime.o"), *(Path(f"sysroot/include/{h}.h") for h in headers)]
for index, path in enumerate(files):
    data = path.read_bytes()
    print(f"static const unsigned char file_{index}[] = {{")
    for off in range(0, len(data), 32):
        print("    " + ",".join(map(str, data[off:off + 32])) + ",")
    print("};")
print("static const struct { const char *path; const unsigned char *data; size_t size; } runtime[] = {")
for index, path in enumerate(files):
    dest = str(path).removeprefix("sysroot/")
    print(f'    {{CC_ROOT "/{dest}", file_{index}, sizeof(file_{index})}},')
print("};")
