import Kernel.Spec.Guarantees.ThreeGuarantees

/-! The measurements come from two `c6i.metal` servers, one boot each. They do not establish the
hardware premises on every machine. -/

namespace Kernel.Spec.Guarantees.Definitions

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

def e820Entry (lo hi : Nat) (type : UInt32) : PhysRange × UInt32 :=
  (⟨BitVec.ofNat 64 lo, hi - lo⟩, type)

/-- Copied from the kernel's boot log on a real `c6i.metal`. Types: 1 usable, 2 reserved,
3 ACPI, 4 NVS. -/
def c6iMetalE820 : List (PhysRange × UInt32) :=
  [ e820Entry 0x000000000000 0x00000009e000 1,
    e820Entry 0x00000009e000 0x0000000a0000 2,
    e820Entry 0x0000000e0000 0x000000100000 2,
    e820Entry 0x000000100000 0x00006e2e2000 1,
    e820Entry 0x00006e2e2000 0x00006f2e2000 4,
    e820Entry 0x00006f2e2000 0x00006f366000 1,
    e820Entry 0x00006f366000 0x00006f3a2000 3,
    e820Entry 0x00006f3a2000 0x00006f41a000 1,
    e820Entry 0x00006f41a000 0x00006f4de000 3,
    e820Entry 0x00006f4de000 0x000070760000 1,
    e820Entry 0x000070760000 0x000070769000 2,
    e820Entry 0x000070769000 0x0000741ce000 1,
    e820Entry 0x0000741ce000 0x0000744ce000 2,
    e820Entry 0x0000744ce000 0x000074efe000 4,
    e820Entry 0x000074efe000 0x000074ffe000 3,
    e820Entry 0x000074ffe000 0x000077800000 1,
    e820Entry 0x000077800000 0x000090000000 2,
    e820Entry 0x0000fd000000 0x0000fe800000 2,
    e820Entry 0x0000fec00000 0x0000fec01000 2,
    e820Entry 0x0000fec80000 0x0000fed01000 2,
    e820Entry 0x0000ff800000 0x000100000000 2,
    e820Entry 0x000100000000 0x004080000000 1 ]

def MemoryMapAccepted (entries : List (PhysRange × UInt32)) : Prop :=
  entries.length * 24 ≤ 4096 ∧
  (∀ e ∈ entries, 0 < e.1.size ∧ e.1.base.toNat + e.1.size < 2 ^ 64 ∧
    (e.2 = 1 → ∀ a ∈ GrubBoot.apertures,
      e.1.base.toNat + e.1.size ≤ a.base.toNat ∨ a.base.toNat + a.size ≤ e.1.base.toNat)) ∧
  entries.Pairwise (fun a b => a.1.base.toNat + a.1.size ≤ b.1.base.toNat) ∧
  (∀ r ∈ ([⟨0x100000#64, 0x3ff00000⟩, ⟨0x100000000#64, 0x3f00000000⟩] : List PhysRange),
    ∃ e ∈ entries, e.2 = 1 ∧ e.1.base.toNat ≤ r.base.toNat ∧
      r.base.toNat + r.size ≤ e.1.base.toNat + e.1.size)

theorem c6iMetalE820_accepted : MemoryMapAccepted c6iMetalE820 := by
  unfold MemoryMapAccepted c6iMetalE820 e820Entry GrubBoot.apertures Uart.page
  decide

/-- PCI bridge register `0x20`: limit bits 31–20 in the upper half, base bits 31–20 in the lower
half. -/
def bridgeMemWindowReg (lo hi : Nat) : UInt32 :=
  (((hi / 0x100000) % 0x1000 * 0x10) * 0x10000 + ((lo / 0x100000) % 0x1000 * 0x10)).toUInt32

/-- PCI bridge register `0x24`: type bit 0 set in both halves marks a 64-bit window. -/
def bridgePrefWindowReg (lo hi : Nat) : UInt32 :=
  (((hi / 0x100000) % 0x1000 * 0x10 + 1) * 0x10000 + ((lo / 0x100000) % 0x1000 * 0x10 + 1)).toUInt32

def barMask32 (size : Nat) : UInt32 := (0x100000000 - size).toUInt32

/-- Words read by our read-only boot probe on a real `c6i.metal` (its lines
`REG pci …_cfg00` to `…_cfg2c`). "log:" quotes the kernel's own boot log on that instance type;
"probe" marks words that log does not show in full. Other registers read all ones, as for an
absent function; the boot model reads no other register of the three devices except the card's
address registers, which it keeps itself, and the identification word of other slots on its bus. -/
def c6iMetalPciConfig (bdf reg : Nat) : UInt32 :=
  if bdf = GrubBoot.endpoint then
    -- log: "NIC 1d0f:ec20 at 30:00.0, class 020000, command 0x0"
    if reg = GrubBoot.PciReg.vendorDevice then 0xec201d0f
    else if reg = GrubBoot.PciReg.classRev then 0x02000000   -- probe: revision byte 0
    else if reg = GrubBoot.PciReg.command then 0x00100000    -- probe: command 0, status 0x0010
    else if reg = GrubBoot.PciReg.headerType then 0          -- probe: single-function device
    else 0xffffffff
  else if bdf = GrubBoot.bridge then
    -- log: "parent bridge 2e:01.0 (1d0f:bec2, buses 0x30302e, command 0x146)
    --       windows: mem 0xa8000000-0xa81fffff, pref 0x22fffd000000-0x22fffdffffff"
    if reg = GrubBoot.PciReg.vendorDevice then 0xbec21d0f
    else if reg = GrubBoot.PciReg.command then 0x00100146    -- probe
    else if reg = GrubBoot.PciReg.classRev then 0x06040000   -- probe: PCI-to-PCI bridge
    else if reg = GrubBoot.PciReg.headerType then 0x00010000 -- probe: bridge header
    else if reg = GrubBoot.PciReg.busNumbers then 0x0030302e
    else if reg = GrubBoot.PciReg.memWindow then bridgeMemWindowReg 0xa8000000 0xa81fffff
    else if reg = GrubBoot.PciReg.prefMemWindow then
      bridgePrefWindowReg 0x22fffd000000 0x22fffdffffff
    else if reg = GrubBoot.PciReg.prefBaseUpper then (0x22fffd000000 / 0x100000000 : Nat).toUInt32
    else if reg = GrubBoot.PciReg.prefLimitUpper then (0x22fffdffffff / 0x100000000 : Nat).toUInt32
    else 0xffffffff
  else if bdf = GrubBoot.serial then
    -- log: "console: PCI 8250 1d0f:8250 at c1:00.0 MMIO 0xea600000"
    if reg = GrubBoot.PciReg.vendorDevice then 0x82501d0f
    else if reg = GrubBoot.PciReg.classRev then 0x07000300   -- probe
    else if reg = GrubBoot.PciReg.headerType then 0          -- probe: single-function device
    else if reg = GrubBoot.PciReg.command then 0x00100146    -- probe
    else if reg = GrubBoot.PciReg.bar0 then 0xea600000
    else 0xffffffff
  else 0xffffffff

/-- BAR sizes from the kernel's boot log on a real `c6i.metal`: BAR0 and BAR1 8 KiB 32-bit,
BAR2 4096 KiB 64-bit prefetchable (low half carries the type bits `0xc`, high half is all ones),
and BARs 4 and 5 read zero. -/
def c6iMetalHardware : GrubBoot.Hardware where
  config := c6iMetalPciConfig
  barMasks := [barMask32 0x2000, barMask32 0x2000, barMask32 0x400000 ||| 0xc, 0xffffffff, 0, 0]

/-! Read on a real `c6i.metal` server (Intel Xeon Platinum 8375C, no hypervisor) in one boot, by our
read-only boot probe, started by the same GRUB build and commands as the kernel. `handoff*` are
saved at its first instruction; the others at its first 64-bit instruction, after the same `CR4`,
`EFER` and `CR0` writes as the kernel's `_start32` (`long_entry`), or are not changed by the mode
switch. The probe printed every value five times, and all five agree. A second boot, on another
server, gave the same values except the x87 pointers `x87LastInstr` and `x87LastData`. -/

structure RecordedRegs where
  handoffCr0    : BitVec 64
  handoffCr4    : BitVec 64
  handoffEfer   : BitVec 64
  handoffEflags : BitVec 64
  cr0           : BitVec 64
  cr4           : BitVec 64
  efer          : BitVec 64
  rflags        : BitVec 64
  rsp           : BitVec 64
  dr6           : BitVec 64
  dr7           : BitVec 64
  xcr0          : BitVec 64
  pat           : BitVec 64
  mtrrDefType   : BitVec 64
  /-- MSRs `0x250`, `0x258`, `0x259`, `0x268` … `0x26F`, in this order. -/
  mtrrFixed     : List (BitVec 64)
  /-- `(base, mask)` of the ten variable ranges, MSRs `0x200` … `0x213`. -/
  mtrrVariable  : List (BitVec 64 × BitVec 64)
  miscEnable    : BitVec 64
  platformInfo  : BitVec 64
  featureEnables : BitVec 64
  memoryControl : BitVec 64
  debugCtl      : BitVec 64
  biosDone      : BitVec 64
  prmrrPhysMask : BitVec 64
  smrrPhysBase  : BitVec 64
  smrrPhysMask  : BitVec 64
  mxcsr         : BitVec 32
  mxcsrMask     : BitVec 32
  x87Control    : BitVec 16
  /-- The 8-bit tag byte of the `FXSAVE` image: one bit per x87 register, `0` = empty. -/
  x87TagByte    : BitVec 8
  x87LastInstr  : BitVec 64
  x87LastData   : BitVec 64
  fmask         : BitVec 64

def c6iMetalRegs : RecordedRegs where
  handoffCr0    := 0x00010013          -- REG raw32 cr0
  handoffCr4    := 0x00000648          -- REG raw32 cr4
  handoffEfer   := 0x800               -- REG raw32 efer
  handoffEflags := 0x00000006          -- REG raw32 eflags
  cr0           := 0x80010033          -- REG at64 cr0
  cr4           := 0x620               -- REG at64 cr4
  efer          := 0xd01               -- REG msr 0xc0000080 IA32_EFER
  rflags        := 0x86                -- REG at64 rflags
  rsp           := 0x01240000          -- REG at64 rsp (the probe's own stack address)
  dr6           := 0xffff0ff0          -- REG at64 dr6
  dr7           := 0x400               -- REG at64 dr7
  xcr0          := 1                   -- REG xcr xcr0
  pat           := 0x0007040600070406  -- REG msr 0x00000277 IA32_PAT
  mtrrDefType   := 0xc00               -- REG msr 0x000002ff IA32_MTRR_DEF_TYPE
  mtrrFixed     := [0x0606060606060606, 0x0606060606060606, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mtrrVariable  := [(0x6, 0x00003f8000000800), (0x80000000, 0x00003fff80000800),
                    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  miscEnable    := 0x850089            -- REG msr 0x000001a0 IA32_MISC_ENABLE
  platformInfo  := 0x0008082df2811d00  -- REG msr 0x000000ce PLATFORM_INFO
  featureEnables := 0                  -- REG msr 0x00000140 MISC_FEATURE_ENABLES
  memoryControl := 0                   -- REG msr 0x00000033 MEMORY_CONTROL_TEST_CTRL
  debugCtl      := 0                   -- REG msr 0x000001d9 IA32_DEBUGCTL
  biosDone      := 3                   -- REG msr 0x00000151 BIOS_DONE
  prmrrPhysMask := 0x400               -- REG msr 0x000001f5 PRMRR_PHYS_MASK
  smrrPhysBase  := 0x78000006          -- REG msr 0x000001f2 IA32_SMRR_PHYSBASE
  smrrPhysMask  := 0xf8000c00          -- REG msr 0x000001f3 IA32_SMRR_PHYSMASK
  mxcsr         := 0x1f80              -- REG fx mxcsr
  mxcsrMask     := 0xffff              -- REG fx mxcsr_mask
  x87Control    := 0x037f              -- REG fx fcw
  x87TagByte    := 0                   -- REG fx ftw_abridged
  x87LastInstr  := 0x48105b17          -- REG fx fip
  x87LastData   := 0xae1515be          -- REG fx fdp
  fmask         := 0x20200             -- REG msr 0xc0000084 IA32_FMASK

/-- The tag word `0xFFFF` is the full form of the recorded tag byte `0`: all eight x87 registers
empty. Inode 3 is Multiboot module 2. Neither witness requires a network exchange. -/
def PremisesInhabited (pin : KernelArtifact) : Prop :=
  (∃ (w : InitialWorld) (env : PlatformEnv) (b₀ : PlatformState), Booted pin w env b₀) ∧
  ∃ (w : InitialWorld) (env : PlatformEnv) (l : GrubBoot.Loader) (cpu : X86.State Ram),
    w.ValidFor pin.layout pin.netCfg ∧
    EnvValid pin.layout env ∧
    GrubBoot.LongEntryLinear pin l env cpu ∧
    l.Valid w env cpu.external ∧
    l.entries = c6iMetalE820 ∧
    cpu.MXCSR = c6iMetalRegs.mxcsr ∧ cpu.FP87_Control = c6iMetalRegs.x87Control ∧
    cpu.FP87_Tag_Word = 0xFFFF#16 ∧
    cpu.FP87_FIP = c6iMetalRegs.x87LastInstr ∧ cpu.FP87_FDP = c6iMetalRegs.x87LastData ∧
    cpu.IA32_FMASK = c6iMetalRegs.fmask ∧
    0 < (w.payload 3).size

end Kernel.Spec.Guarantees.Definitions
