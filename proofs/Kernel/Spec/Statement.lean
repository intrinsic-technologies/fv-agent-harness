import Kernel.Spec.World
import Kernel.Spec.LinkMap

namespace Kernel.Spec.Statement

open X86 X86.Machine X86.Helpers Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World

def concatChunks (chunks : List (Array UInt8)) : ByteArray :=
  ⟨chunks.foldl (init := #[]) Array.append⟩

structure KernelArtifact where
  layout          : LayoutConfig
  netCfg          : FilterConfig
  kernelBytes     : ByteArray
  kernelEntryRip  : BitVec 64
  bootHaltRip     : BitVec 64
  lstarRip        : BitVec 64
  idlePollRip     : BitVec 64   -- `idle_poll_once`, invoked on every iteration of `idle_poll_head`
  bootMbMagicAddr : BitVec 64   -- `boot_mb_magic` symbol address
  bootMbInfoAddr  : BitVec 64   -- `boot_mb_info` symbol address
  idtEntries      : Fin 32 → BitVec 64

def effectiveCfg (art : KernelArtifact) (deviceMac : MacAddr) : FilterConfig :=
  effectiveFilter art.netCfg deviceMac

/-- Supervisor-only boot workspace cleared before the first user transition. -/
def bootScratch : PhysRange := ⟨0x803000#64, 4096⟩

def gdtBase (L : LayoutConfig) : BitVec 64 := L.bootTables.base
def idtBase (L : LayoutConfig) : BitVec 64 := L.bootTables.base + 0x1000#64
def tssBase (L : LayoutConfig) : BitVec 64 := L.bootTables.base + 0x2000#64
def nmiStackTop (L : LayoutConfig) : BitVec 64 := L.bootTables.base + 0x9000#64
def debugStackTop (L : LayoutConfig) : BitVec 64 := L.bootTables.base + 0x20000#64
def kernelStackTop (L : LayoutConfig) : BitVec 64 := L.bootTables.base + 0x40000#64

def encodeBusyTssDescLo (tssPa : BitVec 64) : BitVec 64 :=
  let tssLimit : Nat := 0x2068
  BitVec.ofNat 64 (tssLimit &&& 0xFFFF) |||
  (BitVec.ofNat 64 (tssPa.toNat &&& 0xFFFFFF) <<< 16) |||
  (0x8B#64 <<< 40) ||| -- busy 64-bit TSS after LTR
  (BitVec.ofNat 64 ((tssLimit >>> 16) &&& 0xF) <<< 48) |||
  (BitVec.ofNat 64 ((tssPa.toNat >>> 24) &&& 0xFF) <<< 56)

/-- `0x8E` is `P=1, DPL=0, type=0xE`. -/
def encodeIdtGate (rip : BitVec 64) (csSel : BitVec 16) (ist : Nat) : BitVec 64 × BitVec 64 :=
  let lo16 := BitVec.extractLsb' 0 16 rip
  let mid16 := BitVec.extractLsb' 16 16 rip
  let hi32 := BitVec.extractLsb' 32 32 rip
  let w0 : BitVec 64 :=
    (BitVec.zeroExtend 64 lo16) |||
    ((BitVec.zeroExtend 64 csSel) <<< 16) |||
    ((BitVec.ofNat 64 (ist % 8)) <<< 32) |||
    (0x8E#64 <<< 40) |||
    ((BitVec.zeroExtend 64 mid16) <<< 48)
  (w0, BitVec.zeroExtend 64 hi32)

def mkBootSeg (sel : BitVec 16) (desc descHigh : BitVec 64) (valid stack code is64 : Bool) :
    Segment :=
  { selector := sel
    descriptor := X86.Runtime.InitializedBits.ofValue desc
    descriptor_high := X86.Runtime.InitializedBits.ofValue descHigh
    descriptor_valid := some valid
    is_stack := some stack
    is_code := some code
    is_64bit_mode_data_segment := some is64 }

def mkNullSeg (is64 : Bool) : Segment :=
  mkBootSeg 0 0 0 false false false is64

/-- Inherited from firmware and not reprogrammed by the boot code. Measured on one physical AWS
`c6i.metal` host (Intel Xeon 8375C), on the boot processor; a second probe read the same values.
Hosts whose firmware sets different values are outside every statement.
- `IA32_MTRR_DEF_TYPE`: `E = 1`, `FE = 1`, default type UC.
- Fixed MTRRs: `[0x00000, 0xA0000)` WB, `[0xA0000, 0x100000)` UC.
- Variable MTRRs, on the 46-bit physical domain (measured `PA = 46`): `V00` covers `[0, 512 GiB)`
  WB, `V01` covers `[2 GiB, 4 GiB)` UC (ENA BAR0 and the PCI UART). `V02..V09` were disabled;
  zeroing them is a modeling convention.
- Measured `IA32_MTRRCAP = 0x7d0a`; the model uses `0x508`. The ordinary MTRR lookup agrees on the
  46-bit domain, but the x86 model rejects `0x7d0a` because bit 12 (`PRMRR`) is unsupported.
- `SMRR` is switched on and covers `[0x78000000, 0x80000000)`; `PRMRR` is switched off. The model
  cannot represent an active `SMRR`, so hardware correspondence relies on that range not
  overlapping kernel, DMA, MMIO, or user memory. -/
def c6iMetalPat : BitVec 64 := 0x0007040600070406#64
def c6iMetalMtrrDefType : BitVec 64 := 0x0000000000000c00#64
def c6iMetalMtrrFixed : Vector (BitVec 64) 11 :=
  Vector.ofFn fun i => if i.val < 2 then 0x0606060606060606#64 else 0#64
def c6iMetalMtrrBase : Vector (BitVec 64) 256 :=
  Vector.ofFn fun i =>
    if i.val = 0 then 0x0000000000000006#64
    else if i.val = 1 then 0x0000000080000000#64
    else 0#64
def c6iMetalMtrrMask : Vector (BitVec 64) 256 :=
  Vector.ofFn fun i =>
    if i.val = 0 then 0x00003f8000000800#64
    else if i.val = 1 then 0x00003fff80000800#64
    else 0#64

/-- Module 2 carries only the length of the already-staged protected file, never a source
address. -/
def installBootModules (w : InitialWorld) (mods : BitVec 64) (keyLen : Nat)
    (ram : Ram) : Ram × UInt32 :=
  let core := 0xd00000#64
  let r := ramWriteZeros ram (mods + 32) 32
  let r := ramWriteU32 r (mods + 36) keyLen.toUInt32
  let r := ramWriteBytes r core w.elfController
  let r := ramWriteU32 r (mods + 48) core.toNat.toUInt32
  let r := ramWriteU32 r (mods + 52) (core.toNat + w.elfController.size).toUInt32
  let r := ramWriteZeros r bootScratch.base bootScratch.size
  (r, 4)

def installBootTablesAndModules (art : KernelArtifact) (w : InitialWorld) (env : PlatformEnv)
    (keyLen : Nat) (ram : Ram) : Ram × BitVec 64 :=
  let gdtPa := gdtBase w.layout
  let idtPa := idtBase w.layout
  let tssPa := tssBase w.layout
  let nmiTop := nmiStackTop w.layout
  let ist1Top := debugStackTop w.layout
  let kstackBase := w.layout.bootTables.base + 0x20000#64
  let kstackTop := kernelStackTop w.layout
  let kstackRsp := kstackTop - 8#64
  let tssDescLo := encodeBusyTssDescLo tssPa
  let gdtEntries : List (BitVec 64) :=
    [ 0x0000010000000000#64,  -- 0x00 null
      0x00AF9B000000FFFF#64,  -- 0x08 kernel code64, DPL0, A=1
      0x00CF93000000FFFF#64,  -- 0x10 kernel data,   DPL0, A=1
      0x00CF13000000FFFF#64,  -- 0x18 non-present DPL0 SYSRET base placeholder
      0x00CFF3000000FFFF#64,  -- 0x20 user data,     DPL3, A=1
      0x00AFFB000000FFFF#64,  -- 0x28 user code64,   DPL3, A=1
      tssDescLo, 0#64 ]       -- 0x30 16-byte 64-bit TSS
  let r1 := (List.range gdtEntries.length).foldl (init := ram) fun acc idx =>
    ramWriteU64 acc (gdtPa + BitVec.ofNat 64 (8 * idx)) (gdtEntries.getD idx 0#64)
  let r1b := ramWriteZeros r1 idtPa 4096
  let r2 := (List.finRange 32).foldl (init := r1b) fun acc v =>
    let ist := if v.val == 1 then 1 else if v.val == 2 then 2 else 0
    let (w0, w1) := encodeIdtGate (art.idtEntries v) 0x0008#16 ist
    let off := idtPa + BitVec.ofNat 64 (16 * v.val)
    ramWriteU64 (ramWriteU64 acc off w0) (off + 8) w1
  let r2b := ramWriteZeros r2 tssPa 104
  let r3 := ramWriteU64 r2b (tssPa + 0x04#64) kstackTop
  let r4 := ramWriteU64 r3 (tssPa + 0x24#64) ist1Top
  let r4b := ramWriteU64 r4 (tssPa + 0x2C#64) nmiTop
  let r5 := ramWriteU16 r4b (tssPa + 0x66#64) 0x0068
  let r6 := Nat.fold 8193 (fun i _ acc =>
    PhysicalMemory.write acc (tssPa + 0x68#64 + BitVec.ofNat 64 i) 0xFF) r5
  -- The boot code clears the 128 KiB kernel stack before `call kernel_main`.
  let r6a := ramWriteZeros r6 kstackBase 0x20000
  let r6b := ramWriteU64 r6a kstackRsp art.bootHaltRip
  -- `metal_prepare` clears `[__load_end, K_BOOT_BASE)` around the canonical MBI/params/modules.
  let loadEnd := KernelLinkMap.pinned.loadEndAddr
  let r6c := zeroPhysRange ⟨loadEnd, w.layout.bootTables.base.toNat - loadEnd.toNat⟩ r6b
  let mbBase := w.layout.kernelCode.base + 0x600000#64
  let mbiPa  := mbBase
  let paramsPa := mbBase + 0x1000#64                   -- `struct metal_boot_params`
  let modsPa := mbBase + 0x2000#64
  let m0Pa   := mbBase + 0x100000#64                   -- service ELF
  let m1Pa   := mbBase + 0x300000#64                   -- tools ELF
  -- Binary 40-byte `metal_boot_params`: 32-byte seed followed by little-endian `uint64_t epoch_sec`.
  let r7a := Nat.fold 32 (fun i _ acc =>
    PhysicalMemory.write acc (paramsPa + BitVec.ofNat 64 i) (baByte env.bootSeed i)) r6c
  let r7 := ramWriteU64 r7a (paramsPa + 32#64) env.bootEpochSec.toBitVec
  let r8 := ramWriteBytes r7 m0Pa w.elfService
  let r9 := ramWriteBytes r8 m1Pa w.elfTools
  let r10 := ramWriteU32 r9 modsPa (UInt32.ofNat m0Pa.toNat)
  let r11 := ramWriteU32 r10 (modsPa + 4) (UInt32.ofNat (m0Pa.toNat + w.elfService.size))
  let r12 := ramWriteU32 r11 (modsPa + 16) (UInt32.ofNat m1Pa.toNat)
  let r13 := ramWriteU32 r12 (modsPa + 20) (UInt32.ofNat (m1Pa.toNat + w.elfTools.size))
  let (r13b, modsCount) := installBootModules w modsPa keyLen r13
  let r14 := ramWriteU32 r13b mbiPa 0x0C
  let r15 := ramWriteU32 r14 (mbiPa + 16) (UInt32.ofNat paramsPa.toNat)
  let r16 := ramWriteU32 r15 (mbiPa + 20) modsCount
  let r17 := ramWriteU32 r16 (mbiPa + 24) (UInt32.ofNat modsPa.toNat)
  let r18 := ramWriteU32 r17 art.bootMbMagicAddr 0x2BADB002
  let r19 := ramWriteU32 r18 art.bootMbInfoAddr (UInt32.ofNat mbiPa.toNat)
  (r19, mbiPa)

/-- The first 9 pages (`K_PT_ZERO_BYTES = 0x9000`) hold the roots, low PDs, NIC MMIO PT and UART
PT. -/
def installBootPageTables (L : LayoutConfig) (ram : Ram) : Ram :=
  let ptBase := L.pageTables.base
  let pml4 := L.kernelPml4
  let pdptLow := ptBase + 0x1000#64
  let pdLow := ptBase + 0x4000#64
  let ptLow := ptBase + 0x10000#64
  let pteNonLeaf : BitVec 64 := 0x23#64  -- P | RW | A (U/S = 0)
  let pteLeaf    : BitVec 64 := 0x63#64  -- P | RW | A | D (U/S = 0)
  let r0 := zeroPhysRange ⟨ptBase, 0x9000⟩ ram
  let r1 := ramWriteU64 r0 pml4 (pdptLow ||| pteNonLeaf)
  let r2 := Nat.fold 1 (fun j _ acc =>
    ramWriteU64 acc (pdptLow + BitVec.ofNat 64 (8 * j))
      ((pdLow + BitVec.ofNat 64 (0x1000 * j)) ||| pteNonLeaf)) r1
  let r3 := Nat.fold 512 (fun k _ acc =>
    ramWriteU64 acc (pdLow + BitVec.ofNat 64 (8 * k))
      ((ptLow + BitVec.ofNat 64 (0x1000 * k)) ||| pteNonLeaf)) r2
  let r4 := Nat.fold (512 * 512) (fun p _ acc =>
    let entry := if p == 0 then 0#64 else (BitVec.ofNat 64 (p * 4096) ||| pteLeaf)
    ramWriteU64 acc (ptLow + BitVec.ofNat 64 (8 * p)) entry) r3
  let pdptHigh := ptBase + 0x2000#64
  let pdHigh := ptBase + 0x700000#64
  let ptHigh := ptBase + 0x800000#64
  let firstGiB : Nat := 4
  let endGiB : Nat := 256
  let nGiB : Nat := endGiB - firstGiB
  let r5 := ramWriteU64 r4 (pml4 + BitVec.ofNat 64 (8 * 256)) (pdptHigh ||| pteNonLeaf)
  let r6 := Nat.fold nGiB (fun j _ acc =>
    let gi := firstGiB + j
    ramWriteU64 acc (pdptHigh + BitVec.ofNat 64 (8 * gi))
      ((pdHigh + BitVec.ofNat 64 (0x1000 * gi)) ||| pteNonLeaf)) r5
  let r7 := Nat.fold (nGiB * 512) (fun k _ acc =>
    ramWriteU64 acc (pdHigh + BitVec.ofNat 64 (0x1000 * firstGiB + 8 * k))
      ((ptHigh + BitVec.ofNat 64 (0x1000 * k)) ||| pteNonLeaf)) r6
  Nat.fold (nGiB * 512 * 512) (fun p _ acc =>
    let pa := 0x100000000 + p * 4096
    ramWriteU64 acc (ptHigh + BitVec.ofNat 64 (8 * p)) (BitVec.ofNat 64 pa ||| pteLeaf)) r7

def installWorldPayloads (w : InitialWorld) (ram : Ram) : Ram :=
  w.inodes.foldl (init := ram) fun acc m =>
    if m.isDir then acc
    else
      let bytes := w.payload m.id
      let r1 := Nat.fold m.size (fun i _ r =>
        PhysicalMemory.write r (m.physBase + BitVec.ofNat 64 i) (baByte bytes i)) acc
      let pad := (4096 - m.size % 4096) % 4096
      Nat.fold pad (fun i _ r =>
        PhysicalMemory.write r (m.physBase + BitVec.ofNat 64 (m.size + i)) 0) r1

def bootSecretKeyLen (w : InitialWorld) : Nat :=
  match w.inodes.find? (fun m => !m.isDir && m.path == "/secret/api_token") with
  | some m => m.size
  | none => 0

def enaConfigAt (mac : MacAddr) (mmioBase : BitVec 64) (dma : PhysRange) : Option Ena.Config :=
  if h : ValidNicMmioBase mmioBase ∧ dma.base.toNat + dma.size ≤ enaBarLo then
    some { mac, mmioBase, dma,
           barAligned := h.1.1, inPciHole := h.1.2, dmaBelowHole := h.2 }
  else none

structure BootNic where
  nic  : NicState
  bar0 : BitVec 64
  ram  : Ram

def bootNic (L : LayoutConfig) (mac : MacAddr) (mmioBase : BitVec 64) (ram : Ram) :
    Option BootNic :=
  (enaConfigAt mac mmioBase L.nicDma).map fun cfg =>
    let ram := zeroPhysRange Uart.page ram
    let s := Ena.initializeBar0 cfg ram
    { nic := ⟨cfg, s.nic⟩, bar0 := mmioBase, ram := s.ram }

def inheritedCpu (cpu : X86.State Ram) : InheritedCpu :=
  { zmm := cpu.ZMM, k := cpu.K, cr2 := cpu.CR2,
    dr0 := cpu.DR0, dr1 := cpu.DR1, dr2 := cpu.DR2, dr3 := cpu.DR3,
    kernelGsBase := cpu.IA32_KERNEL_GS_BASE, tpr := cpu.APIC_TPR }

/-- What `fxrstor64` of the kernel's canonical image does to one of vector registers 0–15. -/
def clearXmm (z : BitVec 512) : BitVec 512 :=
  X86.Runtime.assignSlice z 0 128 (0 : X86.Runtime.Bits 128)

def bootZmm (inherited : X86.Runtime.Array 32 (BitVec 512)) : X86.Runtime.Array 32 (BitVec 512) :=
  Vector.ofFn fun i => if i.val < 16 then clearXmm inherited[i] else inherited[i]

/-- `tsc_mhz = 2900` is compiled into ELF `.data` at `0x20d200`. The x87/SSE state is one
`fxrstor64` of `fx_canonical`. -/
def bootStateWithRam (art : KernelArtifact) (w : InitialWorld) (env : PlatformEnv) (r0 : Ram) :
    Option PlatformState :=
  match bootNic w.layout w.deviceMac w.nicMmioBase r0 with
  | none => none
  | some dev =>
  match loadElf64 art.kernelBytes w.layout.kernelCode dev.ram with
  | none => none
  | some (r1, _eEntry) =>
    let keyLen := bootSecretKeyLen w
    let (r2, _mbiPa) := installBootTablesAndModules art w env keyLen r1
    let r3 := installBootPageTables w.layout r2
    let r4 := installWorldPayloads w r3
    let gdtPa := gdtBase w.layout
    let idtPa := idtBase w.layout
    let tssPa := tssBase w.layout
    let kstackRsp := kernelStackTop w.layout - 8#64
    let keyLen64 := BitVec.ofNat 64 keyLen
    let tssDescLo := encodeBusyTssDescLo tssPa
    let gprs0 : X86.Runtime.Array 32 (BitVec 64) :=
      let v := Vector.replicate 32 0#64
      let v := v.set! 4 kstackRsp         -- bootHaltRip pushed
      v.set! 7 keyLen64                   -- RDI = arg 1 (key_len)
    let inherited := w.bootHandoff.cpu
    let cpu : X86.State Ram := {
      (default : X86.State Ram) with
      CPL := 0
      RIP := art.kernelEntryRip
      Next_IP := art.bootHaltRip
      Branch_Taken := true
      GPR := gprs0
      RFLAGS := 0x2#64
      CS := mkBootSeg 0x0008#16 0x00AF9B000000FFFF#64 0#64 true false true false
      SS := mkBootSeg 0x0010#16 0x00CF93000000FFFF#64 0#64 true true false false
      DS := mkNullSeg false
      ES := mkNullSeg false
      FS := mkNullSeg true
      GS := mkNullSeg true
      TR := mkBootSeg 0x0030#16 tssDescLo 0#64 true false false false
      LDTR := mkNullSeg false
      GDTR := { base := gdtPa, limit := 63#16 }
      IDTR := { base := idtPa, limit := 511#16 }
      CR0 := 0x80010033#64   -- PE | MP | ET | NE | WP | PG
      CR3 := w.layout.kernelPml4
      CR4 := 0x620#64        -- PAE | OSFXSR | OSXMMEXCPT
      XCR0 := 1#64
      IA32_EFER := { SCE := 1#1, LME := 1#1, LMA := 1#1, NXE := 1#1 }
      IA32_STAR := 0x0018000800000000#64
      IA32_LSTAR := art.lstarRip
      IA32_FMASK := 0x44700#64
      -- Measured on AWS `c6i.metal`; inherited from firmware.
      IA32_PAT := c6iMetalPat
      IA32_MTRR_DEF_TYPE := c6iMetalMtrrDefType
      MTRR_Fixed := c6iMetalMtrrFixed
      MTRR_Base := c6iMetalMtrrBase
      MTRR_Mask := c6iMetalMtrrMask
      DR6 := 0xFFFF0FF0#64
      DR7 := 0x400#64
      -- Measured on a real `c6i.metal`.
      PLATFORM_INFO := { CPUID_FAULTING_EN := 1 }
      BIOS_DONE := { ENABLE_IA_UNTRUSTED := 1 }
      FP87_Control := 0x037F#16
      FP87_Tag_Word := 0xFFFF#16
      MXCSR := 0x1F80#32
      FXSAVE_MXCSR_Mask := 0x0000FFFF#32
      -- Never set by the kernel: inherited from firmware and GRUB, any value.
      ZMM := bootZmm inherited.zmm
      K := inherited.k
      CR2 := inherited.cr2
      DR0 := inherited.dr0
      DR1 := inherited.dr1
      DR2 := inherited.dr2
      DR3 := inherited.dr3
      IA32_KERNEL_GS_BASE := inherited.kernelGsBase
      APIC_TPR := inherited.tpr
      Current_Event := if w.bootHandoff.interruptPending then .Interrupt_Event else .No_Event
      Interrupt_Vector := Int.ofNat w.bootHandoff.vector.val
      external := r4
      oracle := env.isaOracle
      traceEventsRev := [] }
    some { cpu, nic := dev.nic, stepNum := 0, tsc := env.clock.sample 0, rxCursor := 0 }

def bootState (art : KernelArtifact) (w : InitialWorld) (env : PlatformEnv) : Option PlatformState :=
  let backing (r : PhysRange) (ram : Ram) : Ram :=
    Nat.fold r.size (fun i _ acc =>
      let p := r.base + BitVec.ofNat 64 i
      PhysicalMemory.write acc p (w.bootHandoff.byte p)) ram
  let r0 : Ram :=
    let r := backing w.layout.kernelCode {}
    let r := backing w.layout.bootTables r
    let r := backing w.layout.nicDma r
    let r := backing w.layout.pageTables r
    let r := backing w.layout.ramfsPool r
    (List.finRange 16).foldl (init := r) fun acc i => backing (w.layout.slotRange i) acc
  bootStateWithRam art w env r0

/-- AWS ENA is purely memory-mapped. -/
def NoPortIo (obs : StepObs) : Prop :=
  obs.portReads = [] ∧ obs.portWrites = []

def CpuNicQuiet (obs : StepObs) : Prop :=
  obs.portReads = [] ∧ obs.portWrites = [] ∧ obs.mmioWrites = []

def EmittedFramesAllowed (cfg : FilterConfig) (obs : StepObs) : Prop :=
  ∀ frame ∈ obs.txFrames, allowedEgressFrame cfg frame = true

/-- Leaf 1 ECX[31] is the hypervisor bit; leaf `0x80000001` EDX[20] is NX. -/
def CpuCapabilities (sb : StaticPlatformBindings) : Prop :=
  ∃ hv : Bool, ∀ (s : X86.State Ram) (subleaf : BitVec 32), ∃ top sizes features basic,
    (sb.processor.cpuidBinding.call 1 subleaf).run s = (.ok basic, s) ∧
    basic.2.2.1.getLsbD 31 = hv ∧
    (sb.processor.cpuidBinding.call 0x80000000#32 subleaf).run s = (.ok top, s) ∧
    top.1.toNat ≥ 0x80000008 ∧
    (sb.processor.cpuidBinding.call 0x80000008#32 subleaf).run s = (.ok sizes, s) ∧
    sizes.1.toNat % 256 = sb.processor.config.Max_Physical_Address ∧
    (sb.processor.cpuidBinding.call 0x80000001#32 subleaf).run s = (.ok features, s) ∧
    features.2.2.2.getLsbD 20 = true

def EnvValid (L : LayoutConfig) (env : PlatformEnv) : Prop :=
  env.staticBindings.ValidForLayout L ∧
  CpuCapabilities env.staticBindings ∧
  NumericalPureTotalFor Uart.Bus env.staticBindings.numerical ∧
  env.bootSeed.size = 32

def Ring0StepSafe (env : PlatformEnv) (b : PlatformState) : Prop :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  BitVec.extractLsb' 0 2 b.cpu.CS.selector = 0#2 ∧
  ∃ cpu', (cpuStep env b).1 = some (.next cpu') ∧
    (cpu'.CPL = 0 ∨ cpu'.CPL = 3)

end Kernel.Spec.Statement
