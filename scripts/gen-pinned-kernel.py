#!/usr/bin/env python3
"""Generate Lean kernel and link-map pins from the single AWS bare-metal ENA kernel ELF.

    kernel-aws-metal.elf   c6iMetalLayout (256 GiB AWS c6i.metal, ENA)

Uses `kernel/link_map.py` to recover and audit all 37 verified instruction sites (including
the fixed-work startup page leaf and IST2 scrub sequence), validates the compiled
`boot_layout` ABI block, and emits 512-byte `Array UInt8` chunks, symbol bindings, and
instruction-byte `#guard`s into `proofs/Kernel/Spec/PinnedKernel.lean`. Refreshes the ELF-derived
addresses and image identity in `LinkMap.lean`, preserving the reviewed ABI and AENQ fields.

    python3 scripts/gen-pinned-kernel.py                 # regenerate from kernel/artifacts
    python3 scripts/gen-pinned-kernel.py --check         # report drift without writing
    python3 scripts/gen-pinned-kernel.py --link-map OUT  # also emit machine-readable JSON
"""
import argparse
import json
import re
import struct
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARTIFACTS = ROOT / "kernel" / "artifacts"
SPEC = ROOT / "proofs" / "Kernel" / "Spec"
CHUNK_SIZE = 512

sys.path.insert(0, str(ROOT / "kernel"))
from elf_image import read_elf_vaddr
from link_map import kernel_link_map

# Offsets inside `struct boot_layout_cfg` (kernel/arch/kconst.h, BLC_*).
BLC_RAMFS_PHYS_BASE = 0
BLC_RAMFS_PHYS_SIZE = 8
BLC_PT_PHYS_BASE = 16
BLC_PT_PHYS_SIZE = 24
BLC_SLOT_BASE = 32
BLC_SLOT_SIZE = 160
BLC_SLOT_PML4 = 288
BLC_LOW_MAP_GIB = 416
BLC_HIGH_RAM_BASE = 424
BLC_HIGH_RAM_GIB = 432
BLC_NIC_DMA_BASE = 440
BLC_NIC_DMA_SIZE = 448
BLC_NIC_MMIO_BASE = 456
BLC_NIC_PCI_VENDOR = 464
BLC_NIC_PCI_DEVICE = 466
BLC_NIC_IS_MMIO = 468
BLC_SIZE = 472

GIB = 1 << 30
AWS_METAL_LAYOUT = {
    "direct_maps": (1, 0x100000000, 252),
    "ramfs": (4 * GIB, 43 * GIB),
    "page_tables": (0x01A00000, 0x20000000),
    "nic_dma": (0x01600000, 0x00400000),
    "slot_base": [47 * GIB]
    + [(51 + i * 33) * GIB for i in range(5)]
    + [(216 + i * 4) * GIB for i in range(10)],
    "slot_size": [4 * GIB] + [33 * GIB] * 5 + [4 * GIB] * 10,
    "slot_pml4": [0x01C10000 + i * 0x48000 for i in range(16)],
}

# AWS ENA PCI identity (vendor 0x1D0F, device 0xEC20, MMIO=1, preserved unused BAR word 0xFE000000;
# actual runtime BAR0 0xA8000000 comes from PCI validation).
AWS_ENA_NIC = (0x1D0F, 0xEC20, 1, 0xFE000000)


@dataclass(frozen=True)
class PinnedImage:
    prefix: str
    artifact_name: str
    elf: str
    layout: str
    pins_key: str


IMAGE = PinnedImage(
    prefix="pinned",
    artifact_name="pinnedKernel",
    elf="kernel-aws-metal.elf",
    layout="c6iMetalLayout",
    pins_key="kernel_elf_sha256",
)


def check_boot_layout(img: PinnedImage, data: bytes, syms: dict[str, int]) -> None:
    """Fail unless the ELF's `boot_layout` block matches `c6iMetalLayout` and AWS ENA."""
    blc = read_elf_vaddr(data, syms["boot_layout"], BLC_SIZE)
    u64 = lambda off: struct.unpack_from("<Q", blc, off)[0]
    u64s = lambda off: list(struct.unpack_from("<16Q", blc, off))
    got = {
        "direct_maps": (u64(BLC_LOW_MAP_GIB), u64(BLC_HIGH_RAM_BASE), u64(BLC_HIGH_RAM_GIB)),
        "ramfs": (u64(BLC_RAMFS_PHYS_BASE), u64(BLC_RAMFS_PHYS_SIZE)),
        "page_tables": (u64(BLC_PT_PHYS_BASE), u64(BLC_PT_PHYS_SIZE)),
        "nic_dma": (u64(BLC_NIC_DMA_BASE), u64(BLC_NIC_DMA_SIZE)),
        "slot_base": u64s(BLC_SLOT_BASE),
        "slot_size": u64s(BLC_SLOT_SIZE),
        "slot_pml4": u64s(BLC_SLOT_PML4),
    }
    for field, want in AWS_METAL_LAYOUT.items():
        if got[field] != want:
            raise RuntimeError(
                f"{img.elf}: boot_layout.{field} is {got[field]}, expected {want}"
            )
    vendor, device = struct.unpack_from("<HH", blc, BLC_NIC_PCI_VENDOR)
    is_mmio = struct.unpack_from("<I", blc, BLC_NIC_IS_MMIO)[0]
    got_nic = (vendor, device, is_mmio, u64(BLC_NIC_MMIO_BASE))
    if got_nic != AWS_ENA_NIC:
        raise RuntimeError(
            f"{img.elf}: boot_layout NIC parameters are {got_nic}, expected {AWS_ENA_NIC}"
        )


def chunk_def(name: str, chunk: bytes) -> str:
    return f"def {name} : Array UInt8 := #[{', '.join(f'0x{b:02x}' for b in chunk)}]"


def render(img: PinnedImage, data: bytes, link: dict) -> str:
    syms = {k: int(v, 16) for k, v in link["symbols"].items()}
    sha = link["sha256"]
    check_boot_layout(img, data, syms)
    p = img.prefix

    fcfg = read_elf_vaddr(data, syms["filter_cfg"], 24)
    nh_mac, nic_mac = list(fcfg[0:6]), list(fcfg[6:12])
    local_ip_be, provider_ip_be, provider_port, fcfg_pad = struct.unpack_from("<IIHH", fcfg, 12)
    if fcfg_pad or any(nic_mac):
        raise ValueError("filter template must have zero padding and zero guest MAC")

    idt = [syms["isr_db_ist1"] if v == 1 else syms[f"isr_stub_{v}"] for v in range(32)]
    chunks = [data[i : i + CHUNK_SIZE] for i in range(0, len(data), CHUNK_SIZE)]
    names = [f"elfChunk{i}" for i in range(len(chunks))]

    lines = [
        "import Kernel.Spec.Statement",
        "",
        "-- Generated by scripts/gen-pinned-kernel.py. Do not edit.",
        "namespace Kernel.Spec.PinnedKernel",
        "open Kernel.Spec.Layout Kernel.Spec.PacketFilter Kernel.Spec.Platform Kernel.Spec.World",
        "open Kernel.Spec.Statement",
        "",
    ]
    lines.extend(chunk_def(name, chunk) for name, chunk in zip(names, chunks))
    lines += [
        "",
        f"/-- Exact byte image of `kernel/artifacts/{img.elf}` ({len(data)} bytes, SHA-256",
        f"`{sha}`). -/",
        f"def {p}KernelBytes : ByteArray := concatChunks [",
    ]
    for i in range(0, len(names), 8):
        sep = "," if i + 8 < len(names) else ""
        lines.append(f"  {', '.join(names[i : i + 8])}{sep}")
    lines += [
        "]",
        "",
        f"def {p}FilterConfig : FilterConfig where",
        f"  nextHopMac   := ⟨{', '.join(f'0x{b:02X}' for b in nh_mac)}⟩",
        f"  nicMac       := ⟨{', '.join(f'0x{b:02X}' for b in nic_mac)}⟩",
        f"  localIpBe    := 0x{local_ip_be:08X}",
        f"  providerIpBe := 0x{provider_ip_be:08X}",
        f"  providerPort := {provider_port}",
        "",
        f"def {p}KernelEntryRip  : BitVec 64 := 0x{syms['kernel_main']:X}#64",
        f"def {p}BootHaltRip     : BitVec 64 := 0x{syms['boot_halt']:X}#64",
        f"def {p}LstarRip        : BitVec 64 := 0x{syms['syscall_entry']:X}#64",
        f"def {p}IdlePollRip     : BitVec 64 := 0x{syms['idle_poll_once']:X}#64",
        f"def {p}BootMbMagicAddr : BitVec 64 := 0x{syms['boot_mb_magic']:X}#64",
        f"def {p}BootMbInfoAddr  : BitVec 64 := 0x{syms['boot_mb_info']:X}#64",
        "",
        f"private def {p}IdtTable : Array (BitVec 64) := #[",
    ]
    for v, addr in enumerate(idt):
        lines.append(f"  0x{addr:X}#64{',' if v + 1 < len(idt) else ''}")
    lines += [
        "]",
        "",
        f"def {p}IdtEntries (v : Fin 32) : BitVec 64 :=",
        f"  {p}IdtTable.getD v.val 0#64",
        "",
        f"def {img.artifact_name} : KernelArtifact where",
        f"  layout          := {img.layout}",
        f"  netCfg          := {p}FilterConfig",
        f"  kernelBytes     := {p}KernelBytes",
        f"  kernelEntryRip  := {p}KernelEntryRip",
        f"  bootHaltRip     := {p}BootHaltRip",
        f"  lstarRip        := {p}LstarRip",
        f"  idlePollRip     := {p}IdlePollRip",
        f"  bootMbMagicAddr := {p}BootMbMagicAddr",
        f"  bootMbInfoAddr  := {p}BootMbInfoAddr",
        f"  idtEntries      := {p}IdtEntries",
        "",
        "private def siteBytes (pc : BitVec 64) (expected : Array UInt8) : Bool :=",
        f"  let offset := pc.toNat - {link['segments'][0]['vaddr']} + {link['segments'][0]['fileOff']}",
        f"  {p}KernelBytes.data.extract offset (offset + expected.size) == expected",
        "",
    ]
    for name, site in link["instructions"].items():
        pc_hex = link["sites"][name]
        expected = ", ".join(hex(b) for b in bytes.fromhex(site["bytes"]))
        lines.append(f"#guard siteBytes {pc_hex}#64 #[{expected}]  -- {name}: {site['asm']}")
    lines += ["", "end Kernel.Spec.PinnedKernel", ""]
    return "\n".join(lines)


def render_link_map(source: str, data: bytes, link: dict) -> str:
    """Refresh ELF-derived fields, retaining the reviewed C offsets and AENQ guard sites."""
    syms = link["symbols"]
    sites = link["sites"]
    fields = {
        "elfEntryPc": syms["_start32"],
        "longEntryPc": syms["long_entry"],
        "kernelEntryPc": syms["kernel_main"],
        "bootHaltPc": syms["boot_halt"],
        "faultHaltPc": syms["kernel_fault_halt"],
        "nmiIretqPc": syms["isr_stub_2"],
        "loadEndAddr": syms["__load_end"],
        "bssEndAddr": syms["__bss_end"],
        "gdtTemplateAddr": syms["gdt_template"],
        "bootLayoutReserved": hex(int(syms["boot_layout"], 16) + BLC_NIC_MMIO_BASE),
        "filterCfgAddr": syms["filter_cfg"],
        "filterReservedZeroAddr": hex(int(syms["boot_layout"], 16) + BLC_SIZE),
        "tscMhzAddr": syms["tsc_mhz"],
        "bootMbMagicAddr": syms["boot_mb_magic"],
        "bootMbInfoAddr": syms["boot_mb_info"],
        "txFilterCallPc": sites["tx_filter_call"],
        "txFilterVerdictPc": sites["tx_filter_return"],
        "txChargeFramePc": sites["tx_charge_frames_write"],
        "txChargeBytePc": sites["tx_charge_bytes_write"],
        "txDoorbellPc": sites["tx_doorbell_write"],
        "rxDoorbellPc": sites["rx_doorbell_write"],
        "adminDoorbellPc": sites["admin_doorbell_write"],
        "bootReportEntryPc": sites["boot_report_entry"],
        "uartStatusPollPc": sites["uart_poll_load"],
        "uartStatusPollNextPc": sites["uart_poll_next"],
        "uartTxWritePc": sites["uart_tx_write"],
        "execCloexecPc": syms["fd_close_on_exec"],
        "blockedRetryPc": syms["do_syscall"],
        "rxCopyEntryPc": syms["copy_to_user"],
        "copyFromUserPc": syms["copy_from_user"],
        "copyStrFromUserPc": syms["copy_str_from_user"],
        "bounceBufAddr": syms["kbuf"],
        "execStrBufAddr": syms["exec_strbuf"],
        "pathBufAAddr": syms["path_a"],
        "pathBufBAddr": syms["path_b"],
        "txFramesCounter": syms["tx_used_frames"],
        "txBytesCounter": syms["tx_used_bytes"],
        "adoptedFilterAddr": syms["metal_nic.adopted_filter"],
        "adoptedMacAddr": hex(int(syms["metal_nic.adopted_filter"], 16) + 6),
        "nicOnlineFlag": syms["metal_nic.online"],
        "adminCountAddr": syms["metal_nic.aq_tail"],
        "rxHeadAddr": syms["metal_nic.rx_head"],
        "currentSlotAddr": syms["cur_slot"],
        "procTableBase": syms["procs"],
        "openFileTableBase": syms["ofiles"],
        "pipeTableBase": syms["pipes"],
    }
    values = {k: v if k.endswith("TableBase") else v + "#64" for k, v in fields.items()}
    # Sizes of the kernel transfer buffers, as the symbol table gives them.
    buffer_sizes = {"bounceBufSize": "kbuf", "execStrBufSize": "exec_strbuf", "pathBufSize": "path_a"}
    for field, symbol in buffer_sizes.items():
        values[field] = str(link["sizes"][symbol])
    if link["sizes"]["path_b"] != link["sizes"]["path_a"]:
        raise ValueError("path_a and path_b differ in size")
    stores = [sites[f"private_ist2_store_{i}"] + "#64" for i in range(5)]
    values["privateIst2ScrubPcs"] = "[" + ", ".join(stores) + "]"
    for field, value in values.items():
        source, count = re.subn(rf"^(  {field} +:= ).*$", rf"\g<1>{value}", source, flags=re.M)
        if count != 1:
            raise ValueError(f"expected one assignment for {field} in LinkMap.lean")
    source, count = re.subn(
        r"\([\d,]+ bytes, SHA-256 `[0-9a-f]{64}`\)",
        f"({len(data):,} bytes, SHA-256 `{link['sha256']}`)", source,
    )
    if count != 1:
        raise ValueError("expected one image identity in LinkMap.lean")
    return source


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="report drift without writing")
    parser.add_argument("--from", dest="src_dir", type=Path, default=ARTIFACTS, metavar="DIR")
    parser.add_argument("--link-map", type=Path, metavar="JSON")
    args = parser.parse_args()

    img = IMAGE
    pins = ROOT / "PINS.toml"
    data = (args.src_dir / img.elf).read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        elf = Path(tmp) / img.elf
        elf.write_bytes(data)
        link = kernel_link_map(elf)
        digest = link["sha256"]
        manifest, count = re.subn(
            rf'^{img.pins_key} = "[0-9a-f]{{64}}"$',
            f'{img.pins_key} = "{digest}"',
            pins.read_text(),
            flags=re.MULTILINE,
        )
        if count != 1:
            raise ValueError(f"expected one {img.pins_key} in {pins}")
        link_lean = SPEC / "LinkMap.lean"
        updates = {
            link_lean: render_link_map(link_lean.read_text(), data, link).encode(),
            ARTIFACTS / img.elf: data,
            pins: manifest.encode(),
            SPEC / "PinnedKernel.lean": render(img, data, link).encode(),
        }
        if args.link_map:
            updates[args.link_map] = (json.dumps(link, indent=2) + "\n").encode()

    stale = False
    for path, content in updates.items():
        if path.is_file() and path.read_bytes() == content:
            print(f"{path}: up to date")
        elif args.check:
            print(f"{path}: OUT OF DATE", file=sys.stderr)
            stale = True
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
            print(f"Generated {path}")
    print(f"{img.elf}: {len(data)} bytes, {len(link['instructions'])} verified sites, sha256={digest}")
    return int(stale)


if __name__ == "__main__":
    raise SystemExit(main())
