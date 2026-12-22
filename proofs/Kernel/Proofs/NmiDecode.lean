import Kernel.Proofs.Access
import Kernel.Proofs.Rules

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

omit [Kernel.Proofs.NetworkConfig] in
theorem encoded : Encoded 0x207290 [0x48,0xcf] := by decide +kernel

variable [inst : Bindings] {s u t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem dispatch (ip : Addr) (ctx : Instruction_Context) (rex2 : ctx.rex2_prefix_present = false)
    (fetch : (Mem_Fetch ip 8).run s = (.ok 0xcf,u)) (mode : In64BitMode u) :
    (Decode_Legacy_0 ip ctx).run s = some ((Decode_Legacy_0_Opcode_CF ip ctx).run u) := by
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ fetch,partialSpecM_liftTotal_bind_run _ _ mode]
  rfl

def prepareReturn (s : BusCpu) : BusCpu :=
  {afterFetches (beforeFetch s) 3 with Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64}

omit [Kernel.Proofs.NetworkConfig] in
theorem select (ip : Addr) (ds : Segment) (mode : In64BitMode s) :
    (Decode_Legacy_0_Opcode_CF ip (rexContext ds 0x48)).run s =
      (Instructions.Operations.IRET 64).run {s with Next_IP := BitVec.add ip 1#64} := by
  unfold Decode_Legacy_0_Opcode_CF
  spec_bind_with mode
  spec_bind_rfl!
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  rfl

theorem iret (h : IRQ.Armed s) (code : Immutable s.external.ram)
    (pc : s.RIP = 0x207290)
    (run : (Instructions.Operations.IRET 64).run (prepareReturn s) = (.ok (),t))
    (branch : t.Branch_Taken = true) (clear : t.Repeat_String_Operation = false)
    (mode : In64BitMode t) : X86.Machine.step s = some (.next t) := by
  have enc : Encoded s.RIP [0x48,0xcf] := pc.symm ▸ encoded
  have c := enc.bytes (s := s) code
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have pre : BytesAt (beforeFetch s) (beforeFetch s).RIP [0x48,0xcf] := c
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0xcf,afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf pre enc.low 1 (by decide) (by decide)
  have md : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have dec := dispatch _ (rexContext s.DS 0x48) rfl f md
  rw [select _ _ md] at dec
  have done := dec.trans (congrArg some run)
  have step := IRQ.Library.X86Proofs.step_rex_legacy0 s t h 0x48 0xcf []
    (by unfold RexPrefix; decide) (legacyOpcode_of_check _ ⟨by decide,by decide⟩)
    c enc.low done mode
  have done' : finishStep t = t := by
    unfold finishStep
    rw [ite_eq_right (by simp [branch])]
  rw [finishDecoded_of_clear _ t clear,done'] at step
  exact step

def finishInterrupt (t : BusCpu) : BusCpu :=
  {t with
    Repeat_String_Operation := false
    Repeat_String_RF_Pending := false
    «MSRLIST::In_Process» := false}

omit [Kernel.Proofs.NetworkConfig] in
theorem delivery (s t : BusCpu)
    (arrive : Handle_Asynchronous_Event.run (resetStepFields s) = (.ok true,t)) :
    X86.Machine.step s = some (.next (finishInterrupt t)) := by
  have hr : X86.Helpers.Step.run s = some (.ok (),finishInterrupt t) := by
    unfold X86.Helpers.Step
    simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
      partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
      X86.Default_Error_Code.assign, x86_runtime, pure_bind]
    refine (partialSpecM_bind_run _ _ (t := finishInterrupt t) (value := ()) ?_).trans ?_
    · apply partialSpecM_tryCatch_run
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ arrive)).trans ?_
      rfl
    · rfl
  unfold X86.Machine.step
  rw [hr]
  rfl

end Kernel.Proofs.Direct.Nmi
