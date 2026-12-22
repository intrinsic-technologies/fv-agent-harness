"""ELF64 load and symbol records shared by the core gate and pin generator."""
import struct


def read_elf_vaddr(data: bytes, vaddr: int, size: int) -> bytes:
    """Read `size` bytes at virtual address `vaddr` from an ELF64 PT_LOAD segment."""
    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, _p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, _p_memsz, _p_align = (
            struct.unpack_from("<IIQQQQQQ", data, off)
        )
        if p_type == 1 and p_vaddr <= vaddr and vaddr + size <= p_vaddr + p_filesz:
            file_off = p_offset + (vaddr - p_vaddr)
            return data[file_off : file_off + size]
    raise RuntimeError(f"vaddr {vaddr:#x} (+{size}) not covered by any PT_LOAD filesz")


def elf_facts(data: bytes, wanted: tuple[str, ...] | None = None) -> dict:
    """Retain ELF record positions so the Lean checker can verify names and extents."""
    if data[:7] != b"\x7fELF\x02\x01\x01" or len(data) < 64:
        raise ValueError("expected a little-endian ELF64 image")
    entry, phoff, shoff = struct.unpack_from("<QQQ", data, 24)
    psize, count, ssize, ns = struct.unpack_from("<HHHH", data, 54)
    if psize != 56 or ssize != 64 or phoff+count*psize > len(data) or shoff+ns*ssize > len(data):
        raise ValueError("invalid ELF table bounds")
    segments = []
    for i in range(count):
        typ, flags, off, va, pa, size, mem, align = struct.unpack_from(
            "<IIQQQQQQ", data, phoff+i*psize)
        if typ != 1 or size > mem or off+size > len(data) or max(va, pa)+mem > 2**64:
            raise ValueError(f"invalid load segment {i}")
        if any(s["paddr"]+s["memSize"] > pa or s["vaddr"]+s["memSize"] > va for s in segments):
            raise ValueError("overlapping or unordered load ranges")
        segments.append(dict(index=i, type=typ, flags=flags, fileOff=off, fileSize=size,
                             memSize=mem, vaddr=va, paddr=pa, align=align))
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff+i*ssize) for i in range(ns)]
    tables = [i for i, s in enumerate(sections) if s[1] == 2]
    if len(tables) != 1:
        raise ValueError("expected one ELF symbol table")
    tab = tables[0]
    _, _, _, _, off, length, link, _, _, stride = sections[tab]
    if stride != 24 or length % stride or off+length > len(data) or link >= ns:
        raise ValueError("invalid symbol table")
    st = sections[link]
    if st[1] != 3 or st[4]+st[5] > len(data):
        raise ValueError("invalid symbol string table")
    symbols = {}
    for pos in range(off, off+length, 24):
        index, info, _, sh, va, size = struct.unpack_from("<IBBHQQ", data, pos)
        if not sh or sh >= ns or not index or info & 15 == 4:
            continue
        p = st[4]+index
        name = data[p:data.index(b"\0", p, st[4]+st[5])].decode("ascii")
        if name.startswith("__") or (wanted is not None and name not in wanted):
            continue
        ranges = [s["index"] for s in segments if s["vaddr"] <= va and
                  va+max(size, 1) <= s["vaddr"]+s["memSize"]]
        if name in symbols or len(ranges) != 1:
            raise ValueError(f"duplicate or ambiguous symbol {name}")
        symbols[name] = dict(key=name, segment=ranges[0], va=va, size=size,
                             kind=info & 15, record=pos, nameOff=p)
    return dict(elfBytes=len(data), entryVA=entry, phoff=phoff, phentsize=psize, phnum=count,
                symSection=tab, segments=segments,
                symbols=sorted(symbols.values(), key=lambda s: (s["segment"], s["va"], s["key"])))
