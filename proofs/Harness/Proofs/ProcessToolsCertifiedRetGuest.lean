import Harness.Proofs.ProcessSlotRetSpec
import Kernel.Proofs.BusRet

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified.Ret
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Proofs.Direct.UserAccess (canonical48)
open Kernel.Proofs.Direct.UserStepBus (ret_step_of_run)
open JobChannel.Startup Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Startup.Virtual

variable {home : Window.Home} {live : Window.Present} [Bindings]

private theorem target (s : Virtual.Cpu home live) (v : BitVec 64)
    (h : Virtual.Ok s) (canonical : canonical48 v = true) :
    (Check_New_RIP s.CS v).run s = (.ok (), s) := by
  have pos : Is_Canonical_Wrt_Position v 48 = .ok true := by
    rw [Kernel.Proofs.Direct.UserAccess.position v, canonical]
  have last : Is_Canonical_Wrt_Position (v + BitVec.ofNat 64 1 - 1#64) 48 = .ok true := by
    rw [BitVec.add_sub_cancel]
    exact pos
  have ctl := h.window.ctl
  have can := (isCanonicalWrtPagingMode_zero_run s v true).trans
    (isCanonicalWrtPagingMode_run_of_position s v 1 ctl.cr0.pg ctl.cr4.pae
      ctl.cr4.la57 ctl.lme (cpuidLAM_run_any s h.lam) (by decide) pos last true)
  unfold Check_New_RIP
  spec_bind_with (ctl.cpu.cs.is64Bit s ctl.cpu.efer.lma)
  spec_bind_with can
  rfl

private theorem operation (t : Virtual.Cpu home live) (h : DataModel.DataReady t)
    (hss : t.SS.is_stack = some true) (hcode : t.SS.is_code.isSome)
    (hm64 : t.SS.is_64bit_mode_data_segment.isSome)
    (hr : DataReadable t (stackPtr t) 8) (canonical : canonical48 (stackTop t) = true) :
    (X86.Instructions.Operations.RET_NEAR 64 64 0).run t = (.ok (), retState t) := by
  have hb : DataModel.DataReady (dataAccess t "load") := DataModel.dataReady_of_fixedPart h rfl rfl
  unfold X86.Instructions.Operations.RET_NEAR
  simp only [bitSlice_get_bits_self, assignSlice_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with (popStack_run_data t h hss hcode hm64 (stackPtr t) hr)
  spec_bind_with (get_run _)
  spec_bind_with (isShadowStackEnabled_run_of_cet (dataAccess t "load")
    (DataModel.dataReady_cpl (s := t) h) (StackModel.dataReady_cet (s := t) h))
  simp only [Bool.false_eq_true, ↓reduceIte]
  spec_bind_with (get_run _)
  spec_bind_with (target (dataAccess t "load") (stackTop t) hb canonical)
  spec_bind_with (branchNear_run _ _)
  spec_bind_with (zeroExtend16_zero_run _)
  spec_bind_with (rsp_run _)
  refine (rspWrite_run _ _).trans ?_
  have e : stackPtr t + 8 + (0 : BitVec 64) = stackPtr t + 8 := BitVec.add_zero _
  rw [e]
  rfl

theorem guestEffect {s t : Virtual.Cpu home live}
    (ready : Harness.Spec.Controller.SlotReadyToStep s)
    (code : CodeAt s [0xc3]) (read : DataReadable s (stackPtr s) 8)
    (canonical : canonical48 (stackTop s) = true)
    (step : Kernel.Spec.Machine.stepTo s t) : Effect.Holds (retEffect s) s t := by
  have h := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨ss, cs, mode⟩ := h.stackAt
  have hc := codeIn_guest code
  let ip := BitVec.add s.RIP 1#64
  let z := withNextIP (afterFetches (beforeFetch s) 2) ip
  have op := operation z (DataModel.dataReady_of_fixedPart (h.dataReadyAt 2) rfl rfl)
    ss cs mode (read.of_external_eq rfl) canonical
  have run : X86.Machine.step s Virtual.walk Virtual.delivery =
      some (.next (afterStep s 1 fun u => retState (withNextIP u ip))) :=
    ret_step_of_run s h ss hc.bytesAt (hc.below (by simp) (by simp)) (stackTop s) op
  have eq := run.symm.trans step
  simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at eq
  subst t
  exact ⟨afterStep_ret_rip 1 ip, Operand.read_afterStep_ret_rsp s 1 ip, trivial,
    AgreesExcept.afterStep_ret s 1 ip⟩

end JobChannel.HTTPS.Agent.ProcessTools.Certified.Ret
