import Kernel.Proofs.Instruction
import Kernel.Proofs.Initial

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.PrepJoin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def xmmPart (z : Vector (BitVec 512) 32) : Vector (BitVec 512) 32 :=
  Vector.ofFn fun i => z[i] ^^^ (bootZmm z)[i]

omit [Kernel.Proofs.NetworkConfig] in
theorem xmmPart_boot (z : Vector (BitVec 512) 32) :
    xmmPart (bootZmm z) = Vector.replicate 32 (0#512) := by
  have twice : bootZmm (bootZmm z) = bootZmm z := by
    have clear (x : BitVec 512) : clearXmm (clearXmm x) = clearXmm x :=
      xmmMerge_xmmMerge 0 0 x
    apply Vector.ext
    intro i hi
    simp only [bootZmm, Vector.getElem_ofFn, Fin.getElem_fin]
    split
    · exact clear _
    · rfl
  unfold xmmPart
  rw [twice]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, BitVec.xor_self, Vector.getElem_replicate]

omit [Kernel.Proofs.NetworkConfig] in
private theorem bootZmm_eq {z : Vector (BitVec 512) 32}
    (h : xmmPart z = Vector.replicate 32 (0#512)) : bootZmm z = z := by
  apply Vector.ext
  intro i hi
  have hx := congrArg (fun v => v[i]) h
  simp only [xmmPart, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate] at hx
  have k := congrArg (fun x => z[i] ^^^ x) hx
  rwa [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at k

def stablePart {σ : Type} (s : X86.State σ) : X86.State Unit :=
  {residue s with
    Next_IP := 0
    Branch_Taken := false
    Current_Event := .No_Event
    Interrupt_Vector := 0
    ZMM := xmmPart s.ZMM
    K := default
    CR2 := 0
    DR0 := 0
    DR1 := 0
    DR2 := 0
    DR3 := 0
    IA32_KERNEL_GS_BASE := 0
    APIC_TPR := 0
    oracle := {}
    traceEventsRev := []}

def initialized (L : LayoutConfig) : X86.State Unit :=
  {stablePart { (default : X86.State Unit) with
    CPL := 0
    CS := mkBootSeg 0x8 0x00af9b000000ffff 0 true false true false
    SS := mkBootSeg 0x10 0x00cf93000000ffff 0 true true false false
    DS := mkNullSeg false
    ES := mkNullSeg false
    FS := mkNullSeg true
    GS := mkNullSeg true
    TR := mkBootSeg 0x30 (encodeBusyTssDescLo (tssBase L)) 0 true false false false
    LDTR := mkNullSeg false
    GDTR := { base := gdtBase L, limit := 63 }
    IDTR := { base := idtBase L, limit := 511 }
    CR0 := 0x80010033
    CR3 := L.kernelPml4
    CR4 := 0x620
    XCR0 := 1
    IA32_EFER := { SCE := 1#1, LME := 1#1, LMA := 1#1, NXE := 1#1 }
    IA32_STAR := 0x0018000800000000
    IA32_LSTAR := Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip
    IA32_FMASK := 0x44700
    IA32_PAT := c6iMetalPat
    IA32_MTRR_DEF_TYPE := c6iMetalMtrrDefType
    MTRR_Fixed := c6iMetalMtrrFixed
    MTRR_Base := c6iMetalMtrrBase
    MTRR_Mask := c6iMetalMtrrMask
    DR6 := 0xffff0ff0
    DR7 := 0x400
    PLATFORM_INFO := { CPUID_FAULTING_EN := 1 }
    BIOS_DONE := { ENABLE_IA_UNTRUSTED := 1 }
    FP87_Control := 0x37f
    FP87_Tag_Word := 0xffff
    MXCSR := 0x1f80
    FXSAVE_MXCSR_Mask := 0xffff } with ZMM := Vector.replicate 32 (0#512) }

structure Fixed (s : X86.State Ram) : Prop where
  eq : stablePart s = initialized c6iMetalLayout
  vector : 0 ≤ s.Interrupt_Vector ∧ s.Interrupt_Vector < 256

variable {w : InitialWorld} {e : PlatformEnv} {s t : X86.State Ram}

theorem stable_entry (hw : valid w) (e : PlatformEnv) (m : Ram) (nic : NicState) :
    stablePart (entryState pin w e (bootSecretKeyLen w) m nic).cpu =
      initialized c6iMetalLayout := by
  change {initialized w.layout with ZMM := xmmPart (bootZmm w.bootHandoff.cpu.zmm)} = _
  rw [hw.1.layoutIsC6iMetal, xmmPart_boot]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.raise (hs : Fixed s) (a : Option AsyncSignal) : Fixed (raiseCpuSignal a s) := by
  rcases a with _ | (_ | v)
  · exact hs
  · exact ⟨hs.eq,hs.vector⟩
  · refine ⟨hs.eq,?_⟩
    change (0 : Int) ≤ (v.val : Int) ∧ (v.val : Int) < 256
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.cpuid_faulting (hs : Fixed s) : s.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0 = 0 :=
  congrArg (fun z : X86.State Unit => z.FEATURE_ENABLES.CPUID_GP_ON_CPL_GT_0) hs.eq

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.cpuid_limit (hs : Fixed s) : s.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL = 0 :=
  congrArg (fun z : X86.State Unit => z.IA32_MISC_ENABLE.LIMIT_CPUID_MAXVAL) hs.eq

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.record (hs : Fixed s) {len : Nat} {use : Use} {f : Addr → Bool}
    (book : residue t = Direct.record len use f {s with external := ()}) :
    Fixed t := by
  have stable : stablePart t = beforeFetch (stablePart s) := by
    change stablePart (residue t) = _
    rw [book]
    cases use <;> rfl
  have vector : t.Interrupt_Vector = s.Interrupt_Vector := by
    change (residue t).Interrupt_Vector = _
    rw [book]
    cases use <;> rfl
  constructor
  · rw [stable,hs.eq]
    rfl
  · rw [vector]
    exact hs.vector

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.agree (hs : Fixed s) (ht : stablePart t = initialized c6iMetalLayout)
    (inheritance : inheritedCpu t = {inheritedCpu s with zmm := bootZmm s.ZMM})
    (ip : s.RIP = t.RIP) (next : s.Next_IP = t.Next_IP)
    (branch : s.Branch_Taken = t.Branch_Taken) (regs : s.GPR = t.GPR)
    (flags : s.RFLAGS = t.RFLAGS) (ev : s.Current_Event = t.Current_Event)
    (vec : s.Interrupt_Vector = t.Interrupt_Vector) (oracle : s.oracle = t.oracle) :
    s = {t with external := s.external, traceEventsRev := s.traceEventsRev} := by
  have cleared : bootZmm s.ZMM = s.ZMM := by
    apply bootZmm_eq
    calc
      xmmPart s.ZMM = (stablePart s).ZMM := rfl
      _ = (initialized c6iMetalLayout).ZMM := congrArg (·.ZMM) hs.eq
      _ = Vector.replicate 32 (0#512) := rfl
  rw [cleared] at inheritance
  have same : inheritedCpu t = inheritedCpu s := inheritance
  let fill := fun (z : X86.State Unit) (x : X86.State Ram) (v : InheritedCpu) =>
    ({z with
      ZMM := v.zmm
      K := v.k
      CR2 := v.cr2
      DR0 := v.dr0
      DR1 := v.dr1
      DR2 := v.dr2
      DR3 := v.dr3
      IA32_KERNEL_GS_BASE := v.kernelGsBase
      APIC_TPR := v.tpr
      RIP := x.RIP
      Next_IP := x.Next_IP
      Branch_Taken := x.Branch_Taken
      GPR := x.GPR
      RFLAGS := x.RFLAGS
      Current_Event := x.Current_Event
      Interrupt_Vector := x.Interrupt_Vector
      oracle := x.oracle
      external := s.external
      traceEventsRev := s.traceEventsRev} : X86.State Ram)
  change fill (stablePart s) s (inheritedCpu s) = fill (stablePart t) t (inheritedCpu t)
  rw [hs.eq,ht,same]
  dsimp only [fill]
  rw [ip,next,branch,regs,flags,ev,vec,oracle]

end Kernel.Proofs.Direct.PrepJoin
