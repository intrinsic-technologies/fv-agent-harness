import Kernel.Proofs.SysTransitionReturn

namespace Kernel.Proofs.Direct.SysTransition.FromTrap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

theorem null_eq {old : Segment} (stack : old.is_stack = some true)
    (code : old.is_code = some false) (data : old.is_64bit_mode_data_segment = some false) :
    nullDataSegment old = nullDataSegment returnSS := by
  unfold nullDataSegment
  rw [stack,code,data]
  rfl

structure Ready (s : BusCpu) : Prop where
  core : ReturnReady {s with SS := DescriptorRead.kss}
  ss : s.SS = nullDataSegment returnSS

variable {s : BusCpu}

theorem Ready.mode (h : Ready s) : In64BitMode s :=
  h.core.mode.of_cs_lma_eq rfl rfl

theorem Ready.exitMode (h : Ready s) : In64BitMode (exit s) :=
  in64BitMode_of_flatCode64 (show FlatCode64 (exit s).CS from returnCS_flat h.core.cs) h.core.lma

theorem null_op (h : Ready s) :
    (Instructions.Operations.SYSRET 64).run s = (.ok (),exit s) := by
  have cr4 : s.CR4 = 0x620#64 := h.core.cr4
  have sce : s.IA32_EFER.SCE = 1 := h.core.sce
  have priv : s.CPL = 0 := h.core.kernel
  have code : kernelCode s.CS := h.core.cs
  have la : CR4.LA57.run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [cr4]; rfl
  have rcx : RCX.run s = (.ok (regRcx s),s) := rfl
  have can : Is_Canonical_Wrt_Position (regRcx s) 48 = .ok true := canonical_user h.core.low
  unfold Instructions.Operations.SYSRET
  spec_bind_with rfl
  spec_bind_with h.mode
  spec_bind_with (get_run s)
  rw [sce]
  spec_bind_with (get_run s)
  rw [priv]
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
  have star : u.IA32_STAR = 0x0018000800000000#64 := h.core.star
  rw [star]
  iterate 15 spec_bind_with rfl
  let v := {u with CS := returnCS s.CS, RIP := regRcx s, Branch_Taken := true, CPL := 3}
  refine Eq.trans (specM_bind_run _ _ (value := ()) (t := v) ?_) ?_
  · have cs : u.CS = s.CS := rfl
    dsimp only
    rw [cs]
    unfold v
    rcases code with old|old <;> rw [old]
    · exact far u (returnCS kcs) (regRcx s) h.core.cr0 h.core.lma
    · exact far u (returnCS entryCS) (regRcx s) h.core.cr0 h.core.lma
  have shadow : (CET.Is_Shadow_Stack_Enabled 3).run v = (.ok false,v) := by
    unfold CET.Is_Shadow_Stack_Enabled
    spec_run [CR4.CET => cet_off v h.core.cr4]
  spec_bind_with (get_run v)
  spec_bind_with shadow
  spec_bind_with (get_run v)
  have st : v.IA32_STAR = 0x0018000800000000#64 := h.core.star
  rw [st]
  spec_bind_with rfl
  let w := {v with SS := {nullDataSegment returnSS with selector := 0x23}}
  have sel : (SS.setselector 0x23).run v = (.ok (),w) := by
    have hs : v.SS = nullDataSegment returnSS := h.ss
    change (Except.ok (),{v with SS := {v.SS with selector := 0x23}}) = _
    rw [hs]
  spec_bind_with sel
  iterate 35 spec_bind_with rfl
  dsimp only [w]
  rfl

variable [inst : Bindings]

theorem null_step [model : MemoryModel Uart.Bus] (armed : IRQ.Armed s) (h : Ready s)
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
  have ready : Ready (beforeSysret s) :=
    ⟨⟨h.core.cr0,h.core.cr4,h.core.lma,h.core.sce,h.core.star,h.core.kernel,h.core.cs,rfl,h.core.low⟩,h.ss⟩
  have dec := dispatch_sysret _ s.DS f mode
  rw [select_sysret _ _ mode] at dec
  have done := dec.trans (congrArg some (null_op ready))
  have step := IRQ.Library.X86Proofs.step_rex_legacy1 s (leave s) armed 0x48 0x07 []
    (by unfold RexPrefix; decide) (by decide) code low done ready.exitMode
  rw [finishDecoded_of_clear _ (leave s) armed.ready.repeatClear] at step
  exact step

end Kernel.Proofs.Direct.SysTransition.FromTrap
