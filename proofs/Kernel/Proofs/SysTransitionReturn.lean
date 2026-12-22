import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.Reuse
import Kernel.Proofs.Access
import X86Proofs.Step.PrefixScan

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem canonical_user {a : Addr} (h : a.toNat < 2^47) :
    Is_Canonical_Wrt_Position a 48 = .ok true := by
  change (if a.extractLsb' 47 1 == (0 : BitVec 1)
    then Except.ok (a.extractLsb' 48 16 == (0 : BitVec 16))
    else Except.ok (a.extractLsb' 48 16 == BitVec.allOnes 16)) = _
  have cut (n w : Nat) (hn : 47 ≤ n) : a.extractLsb' n w = 0 := by
    have lt := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt lt]
  rw [cut 47 1 (by decide),cut 48 16 (by decide)]
  rfl

def kernelCode (seg : Segment) := seg = kcs ∨ seg = entryCS

def returnCS (seg : Segment) : Segment :=
  {seg with selector := 0x2b, descriptor := seg.descriptor.writeSlice 45 2 3}

def returnSS := mkBootSeg 0x23 0x00cff3000000ffff 0 true true false false

def returnFlags (f : Addr) := (f &&& 0x3c7fd7) ||| 2

def exit (s : BusCpu) : BusCpu :=
  { s with
    CS := returnCS s.CS
    SS := returnSS
    RIP := regRcx s
    RFLAGS := returnFlags s.GPR[11]
    CPL := 3
    Branch_Taken := true }

theorem returnCS_flat {seg : Segment} (hc : kernelCode seg) : FlatCode64 (returnCS seg) := by
  have mode {σ : Type} (s : X86.State σ) (hl : s.IA32_EFER.LMA = 1) :
      (Is_64Bit_Code_Segment (returnCS seg)).run s = (.ok true,s) := by
    unfold Is_64Bit_Code_Segment
    rcases hc with rfl|rfl <;>
      change (Except.ok (s.IA32_EFER.LMA == (1 : BitVec 1) && true && true && true),s) = _
    all_goals rw [hl]; rfl
  refine ⟨fun _ hl => mode _ hl,fun s off hl => ?_⟩
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (mode s hl)]
  rcases hc with rfl|rfl <;> rfl

structure ReturnReady (s : BusCpu) : Prop where
  cr0 : s.CR0 = 0x80010033#64
  cr4 : s.CR4 = 0x620#64
  lma : s.IA32_EFER.LMA = 1
  sce : s.IA32_EFER.SCE = 1
  star : s.IA32_STAR = 0x0018000800000000#64
  kernel : s.CPL = 0
  cs : kernelCode s.CS
  ss : s.SS = DescriptorRead.kss
  low : (regRcx s).toNat < 2^47

variable {s t : BusCpu}

theorem ReturnReady.mode (h : ReturnReady s) : In64BitMode s := by
  apply in64BitMode_of_flatCode64 _ h.lma
  rcases h.cs with a|a
  · rw [a]; exact kcs_flat
  · rw [a]; exact entryCS_flat

theorem exit_mode (h : ReturnReady s) : In64BitMode (exit s) :=
  in64BitMode_of_flatCode64 (show FlatCode64 (exit s).CS from returnCS_flat h.cs) h.lma

theorem sysret_op (h : ReturnReady s) :
    (Instructions.Operations.SYSRET 64).run s = (.ok (),exit s) := by
  have la : CR4.LA57.run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  have rcx : RCX.run s = (.ok (regRcx s),s) := rfl
  have can := canonical_user h.low
  unfold Instructions.Operations.SYSRET
  spec_bind_with rfl
  spec_bind_with h.mode
  spec_bind_with (get_run s)
  rw [h.sce]
  spec_bind_with (get_run s)
  rw [h.kernel]
  refine Eq.trans (specM_bind_run _ _ (value := false) (t := s) ?_) ?_
  · spec_bind_with rcx
    spec_bind_with la
    spec_bind_with (liftM_run_of_ok can s)
    rfl
  spec_bind_with rcx
  iterate 3 spec_bind_with rfl
  let u := {s with RFLAGS := returnFlags s.GPR[11]}
  spec_bind_with (get_run u)
  spec_bind_with (get_run u)
  have star : u.IA32_STAR = 0x0018000800000000#64 := h.star
  rw [star]
  iterate 15 spec_bind_with rfl
  let v := {u with CS := returnCS s.CS, RIP := regRcx s, Branch_Taken := true, CPL := 3}
  refine Eq.trans (specM_bind_run _ _ (value := ()) (t := v) ?_) ?_
  · have cs : u.CS = s.CS := rfl
    dsimp only
    rw [cs]
    unfold v
    rcases h.cs with old|old <;> rw [old]
    · exact far u (returnCS kcs) (regRcx s) h.cr0 h.lma
    · exact far u (returnCS entryCS) (regRcx s) h.cr0 h.lma
  have shadow : (CET.Is_Shadow_Stack_Enabled 3).run v = (.ok false,v) := by
    unfold CET.Is_Shadow_Stack_Enabled
    spec_run [CR4.CET => cet_off v h.cr4]
  spec_bind_with (get_run v)
  spec_bind_with shadow
  spec_bind_with (get_run v)
  have st : v.IA32_STAR = 0x0018000800000000#64 := h.star
  rw [st]
  spec_bind_with rfl
  let w := {v with SS := {DescriptorRead.kss with selector := 0x23}}
  have sel : (SS.setselector 0x23).run v = (.ok (),w) := by
    have hs : v.SS = DescriptorRead.kss := h.ss
    change (Except.ok (),{v with SS := {v.SS with selector := 0x23}}) = _
    rw [hs]
  spec_bind_with sel
  iterate 35 spec_bind_with rfl
  dsimp only [w]
  rfl

theorem encoded_sysret : Encoded 0x207159 [0x48,0x0f,0x07] := by decide +kernel

irq_rule X86Proofs.step_rex_legacy1

variable [inst : Bindings]

theorem dispatch_sysret (ip : Addr) (ds : Segment)
    (fetch : (Mem_Fetch ip 8).run s = (.ok 0x07,t)) (mode : In64BitMode t) :
    (Decode_Legacy_1 ip (rexContext ds 0x48)).run s =
      some ((Decode_Legacy_1_Opcode_07 ip (rexContext ds 0x48)).run t) := by
  unfold Decode_Legacy_1
  have rex2 : (rexContext ds 0x48).rex2_prefix_present = false := rfl
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ fetch,partialSpecM_liftTotal_bind_run _ _ mode]
  rfl

omit inst in
theorem select_sysret (ip : Addr) (ds : Segment) (mode : In64BitMode s) :
    (Decode_Legacy_1_Opcode_07 ip (rexContext ds 0x48)).run s =
      (Instructions.Operations.SYSRET 64).run {s with Next_IP := BitVec.add ip 1#64} := by
  unfold Decode_Legacy_1_Opcode_07
  spec_bind_with mode
  iterate 3 spec_bind_with rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  rfl

def beforeSysret (s : BusCpu) : BusCpu :=
  {afterFetches (beforeFetch s) 4 with Next_IP := BitVec.add (BitVec.add s.RIP 2#64) 1#64}

def leave (s : BusCpu) := exit (beforeSysret s)

theorem sysret_step [model : MemoryModel Uart.Bus] (armed : IRQ.Armed s) (h : ReturnReady s)
    (code : BytesAt s s.RIP [0x48,0x0f,0x07])
    (low : s.RIP.toNat + 3 ≤ model.toMemoryLayout.limit) :
    X86.Machine.step s = some (.next (leave s)) := by
  let x := afterFetches (beforeFetch s) 4
  have hf := MemoryModel.modelReady_fetchReady (s := s) armed.model
  have f : (Mem_Fetch (BitVec.add s.RIP 2#64) 8).run (afterFetches (beforeFetch s) 3) =
      (.ok 0x07,x) :=
    memFetch_run_of_bytesAt (beforeFetch s) 3 hf (bytes := [0x48,0x0f,0x07])
      code low 2 (by decide) (by decide)
  have mode : In64BitMode x := h.mode.of_cs_lma_eq rfl rfl
  have ready : ReturnReady (beforeSysret s) :=
    ⟨h.cr0,h.cr4,h.lma,h.sce,h.star,h.kernel,h.cs,h.ss,h.low⟩
  have dec := dispatch_sysret _ s.DS f mode
  rw [select_sysret _ _ mode] at dec
  have done := dec.trans (congrArg some (sysret_op ready))
  have step := IRQ.Library.X86Proofs.step_rex_legacy1 s (leave s) armed 0x48 0x07 []
    (by unfold RexPrefix; decide) (by decide) code low done (exit_mode ready)
  rw [finishDecoded_of_clear _ (leave s) armed.ready.repeatClear] at step
  exact step

end Kernel.Proofs.Direct.SysTransition
