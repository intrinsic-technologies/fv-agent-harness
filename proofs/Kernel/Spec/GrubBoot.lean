import Kernel.Spec.Guarantees.Common
import Kernel.Spec.GrubBoot.Loader
import Kernel.Spec.GrubBoot.State

namespace Kernel.Spec.GrubBoot

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees

/-- Temporary IDT at the bottom of the boot stack, with only the vector 2 (NMI) gate. -/
def earlyIdt (art : KernelArtifact) (r : Ram) : Ram :=
  let base := 0x01220000#64
  let (lo, hi) := encodeIdtGate (art.idtEntries 2) 8 0
  let r := ramWriteZeros r base 32
  let r := ramWriteU64 (ramWriteU64 r (base + 32) lo) (base + 40) hi
  ramWriteU32 (ramWriteU16 r (base + 48) 47) (base + 50) base.toNat.toUInt32

/-- The x86 model needs these fields set, or `Load_Stack_Segment`, `Load_Data_Segment`,
`Null_Segment`, `LTR` and `LLDT` fault with `.uninitializedRead`. -/
def withSegRole (seg : X86.Helpers.Segment) (stack code is64 : Bool) : X86.Helpers.Segment :=
  { seg with
    descriptor_valid := some (seg.descriptor_valid.getD false)
    is_stack := some stack
    is_code := some code
    is_64bit_mode_data_segment := some is64 }

/-- Register 4 is the stack pointer, loaded by `_start32`. Registers 16–31 exist only in the model
(the APX extension, absent on this processor). -/
def longGpr (g : X86.Runtime.Array 32 (BitVec 64)) : X86.Runtime.Array 32 (BitVec 64) :=
  Vector.ofFn fun i => if i.val = 4 then kernelStackTop c6iMetalLayout
    else if i.val < 16 then g[i] else 0

/-- `0x8d5` keeps the six arithmetic flags (carry, parity, adjust, zero, sign, overflow).
`_start32` clears the interrupt and direction flags (`cli`, `cld`); the other clear flags are the
assumption `A-FLAGS` (see `longCpu`). -/
def longFlags (f : BitVec 64) : BitVec 64 :=
  BitVec.or (BitVec.and f 0x8d5#64) 2#64

/-- Fields copied from `cpu` are unconstrained; the boot code overwrites or never writes them.
The other fields are fixed by the 32-bit boot code `_start32`, by the processor, or by these
assumptions about firmware and GRUB. Each was read by a boot probe on two `c6i.metal` servers, one
boot each. No other server was measured.
- `A-CR0`: GRUB hands over with cache-disable and not-write-through clear. Measured:
  `CR0 = 0x00010013`, which the boot code turns into `0x80010033`.
- `A-FLAGS`: the trap, I/O-privilege, nested-task, resume, alignment-check, virtual-interrupt and
  identification flags are clear. Multiboot only promises this for two other flags. Measured:
  `EFLAGS = 0x6`.
- `A-STACK`: the upper 32 bits of the stack pointer are zero after the 32-bit load. Measured.
- `A-DEBUG`: `DR6` and `DR7` hold their reset values (no breakpoint armed). Measured.
- `A-XCR0`: `XCR0 = 1`, its reset value. Measured.
- `A-PAT`: `IA32_PAT` and the MTRRs hold the measured values. Measured a second time, on another
  boot: the same values.
- `A-EVENT`: no interrupt is being delivered and none is blocked. This is model bookkeeping, not a
  register, so it stays an assumption.

Left at the model default (zero or `false`):
- Features the kernel never switches on: `VMX_*`, `VMCS::*`, `TSX::*`, shadow stacks and branch
  tracking (this processor has neither), protection keys, `FRED`, `MONITOR`, `SMM::In_SMM`.
- `IA32_MISC_ENABLE`, `FEATURE_ENABLES`, `MEMORY_CONTROL`, `IA32_DEBUGCTL`, `PRMRR_PHYS_MASK`.
  Measured: all are zero.
- `AET_EVENT_CTRL`. Not measured: its register address is not public. It has no effect while
  `DR7` enables no breakpoint, and ring 3 cannot write `DR7`.
- `IA32_SMRR_PHYSBASE`/`IA32_SMRR_PHYSMASK`. Measured and different: the real machine has a
  system-management range `[0x78000000, 0x80000000)` switched on, which the x86 model cannot
  represent. -/
def longCpu (env : PlatformEnv) (cpu : X86.State Ram) (ram : Ram) : X86.State Ram :=
  { (default : X86.State Ram) with
    RIP := KernelLinkMap.pinned.longEntryPc
    CPL := 0
    GPR := longGpr cpu.GPR
    RFLAGS := longFlags cpu.RFLAGS
    -- Overwritten by the boot code's `fxrstor64` before any floating-point or vector instruction.
    MXCSR := cpu.MXCSR
    FP87 := cpu.FP87
    FP87_Control := cpu.FP87_Control
    FP87_Status := cpu.FP87_Status
    FP87_Tag_Word := cpu.FP87_Tag_Word
    FP87_FIP := cpu.FP87_FIP
    FP87_FDP := cpu.FP87_FDP
    FP87_FOP := cpu.FP87_FOP
    FP87_FCS := cpu.FP87_FCS
    FP87_FDS := cpu.FP87_FDS
    -- Written by the boot code before `kernel_entry`.
    IA32_STAR := cpu.IA32_STAR
    IA32_LSTAR := cpu.IA32_LSTAR
    IA32_FMASK := cpu.IA32_FMASK
    -- The kernel never writes these.
    ZMM := cpu.ZMM
    K := cpu.K
    CR2 := cpu.CR2
    DR0 := cpu.DR0
    DR1 := cpu.DR1
    DR2 := cpu.DR2
    DR3 := cpu.DR3
    IA32_KERNEL_GS_BASE := cpu.IA32_KERNEL_GS_BASE
    APIC_TPR := cpu.APIC_TPR
    CS := mkBootSeg 8 0x00af9b000000ffff 0 true false true false
    SS := mkBootSeg 0x10 0x00cf93000000ffff 0 true true false false
    DS := withSegRole cpu.DS false false false
    ES := withSegRole cpu.ES false false false
    FS := withSegRole cpu.FS false false true
    GS := withSegRole cpu.GS false false true
    TR := withSegRole cpu.TR false false false
    LDTR := withSegRole cpu.LDTR false false false
    CR0 := 0x80010033#64
    CR3 := c6iMetalLayout.kernelPml4
    CR4 := 0x620#64
    XCR0 := 1
    IA32_EFER := { SCE := 1#1, LME := 1#1, LMA := 1#1, NXE := 1#1 }
    -- Measured firmware values. Measured max linear width is `57`; the model uses `48`.
    IA32_PAT := c6iMetalPat
    IA32_MTRR_DEF_TYPE := c6iMetalMtrrDefType
    MTRR_Fixed := c6iMetalMtrrFixed
    MTRR_Base := c6iMetalMtrrBase
    MTRR_Mask := c6iMetalMtrrMask
    DR6 := 0xffff0ff0#64
    DR7 := 0x400#64
    -- Measured on a real `c6i.metal`: the processor reports that CPUID faulting is available, and
    -- firmware has set its "BIOS done" bit.
    PLATFORM_INFO := { CPUID_FAULTING_EN := 1 }
    BIOS_DONE := { ENABLE_IA_UNTRUSTED := 1 }
    FXSAVE_MXCSR_Mask := 0xffff#32
    GDTR := { base := c6iMetalLayout.bootTables.base, limit := 63 }
    IDTR := { base := 0x01220000#64, limit := 47 }
    Current_Event := .No_Event
    Interrupt_Vector := 0
    Event_Blocked := default
    oracle := env.isaOracle
    traceEventsRev := []
    external := ram }

theorem withSegRole_idem (seg : X86.Helpers.Segment) (stack code is64 : Bool) :
    withSegRole (withSegRole seg stack code is64) stack code is64 =
      withSegRole seg stack code is64 := rfl

theorem longGpr_idem (g : X86.Runtime.Array 32 (BitVec 64)) : longGpr (longGpr g) = longGpr g := by
  unfold longGpr
  ext i hi
  simp only [Vector.getElem_ofFn]
  split
  · rfl
  · split
    · rename_i h4 h16
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, h4, h16, ↓reduceIte]
    · rfl

theorem longFlags_idem (f : BitVec 64) : longFlags (longFlags f) = longFlags f := by
  unfold longFlags
  show ((f &&& 0x8d5#64 ||| 2#64) &&& 0x8d5#64) ||| 2#64 = f &&& 0x8d5#64 ||| 2#64
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and]
  cases f[i] <;> cases (0x8d5#64)[i] <;> cases (2#64)[i] <;> rfl

theorem longCpu_idem (env : PlatformEnv) (c : X86.State Ram) (ram : Ram) :
    longCpu env (longCpu env c ram) ram = longCpu env c ram := by
  unfold longCpu
  simp only [longGpr_idem, longFlags_idem, withSegRole_idem]

/-- The 32→64-bit transition before `long_entry` is trusted, not modeled. `loadElf64` leaves
inter-segment and trailing BSS alignment padding unconstrained; GRUB's linear Multiboot load
zero-fills it. -/
def LongEntry (art : KernelArtifact) (l : Loader) (env : PlatformEnv) (cpu : X86.State Ram) : Prop :=
  let lm := KernelLinkMap.pinned
  ∃ raw loaded : Ram,
    Backed raw ⟨0x100000#64, 0x3ff00000⟩ ∧ Backed raw ⟨0x100000000#64, 0x3f00000000⟩ ∧
    (∀ r ∈ apertures, ∀ a, r.contains a → PhysicalMemory.read raw a = none) ∧
    loadElf64 art.kernelBytes c6iMetalLayout.kernelCode raw = some (loaded, lm.elfEntryPc) ∧
    let r := ramWriteU32 loaded art.bootMbMagicAddr 0x2badb002
    let r := ramWriteU32 r art.bootMbInfoAddr l.info.toNat.toUInt32
    let r := ramWriteBytes r c6iMetalLayout.bootTables.base (ramReadBytes r lm.gdtTemplateAddr 64)
    let r := installBootPageTables c6iMetalLayout (zeroPhysRange ⟨c6iMetalLayout.pageTables.base, 0x9000⟩ r)
    cpu = longCpu env cpu (earlyIdt art r)

def LongEntryLinear (art : KernelArtifact) (l : Loader) (env : PlatformEnv) (cpu : X86.State Ram) :
    Prop :=
  let lm := KernelLinkMap.pinned
  ∃ raw loaded : Ram,
    Backed raw ⟨0x100000#64, 0x3ff00000⟩ ∧ Backed raw ⟨0x100000000#64, 0x3f00000000⟩ ∧
    (∀ r ∈ apertures, ∀ a, r.contains a → PhysicalMemory.read raw a = none) ∧
    loadElf64Linear art.kernelBytes c6iMetalLayout.kernelCode raw = some (loaded, lm.elfEntryPc) ∧
    let r := ramWriteU32 loaded art.bootMbMagicAddr 0x2badb002
    let r := ramWriteU32 r art.bootMbInfoAddr l.info.toNat.toUInt32
    let r := ramWriteBytes r c6iMetalLayout.bootTables.base (ramReadBytes r lm.gdtTemplateAddr 64)
    let r := installBootPageTables c6iMetalLayout (zeroPhysRange ⟨c6iMetalLayout.pageTables.base, 0x9000⟩ r)
    cpu = longCpu env cpu (earlyIdt art r)

/-- Only the 40-byte IST2 NMI frame `[0x1208fd8, 0x1209000)` can carry pre-entry NMI bytes: the
boot code arms IST2 before `lidt` and clears the entire 128 KiB kernel stack before
`call kernel_main`. -/
def entryWorld (w : InitialWorld) (original : Ram) (s : State) : InitialWorld :=
  { w with handoff := {
      byte := fun p => if 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 then
          ramReadByte s.cpu.external p
        else ramReadByte original p
      interruptPending := s.cpu.Current_Event == .Interrupt_Event
      vector := ⟨s.cpu.Interrupt_Vector.toNat % 256, Nat.mod_lt _ (by decide)⟩
      cpu := inheritedCpu s.cpu } }

end Kernel.Spec.GrubBoot
