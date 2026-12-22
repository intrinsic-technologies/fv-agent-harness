import Kernel.Proofs.UserFaultCheckedSwitch
import Kernel.Proofs.AssemblySliceFaultPeer
import Kernel.Proofs.AssemblySliceFaultApproach
import Kernel.Proofs.AssemblySliceFaultLoad

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (root TrapSwitchReturn)
open Kernel.Proofs.Direct.SlotModel.Schedule (RetryRoot RetryDecision RetryFrame retrySp roundSlot)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Retry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {idle : Bool} {first n : Nat} {ret : Addr}
  {y : View} {a c : PlatformState}

theorem RetryApproach.root (h : RetryApproach idle first n ret true y) :
    RetryRoot idle first n ret y := h

theorem RetryApproach.decision (h : RetryApproach idle first n ret false y) :
    RetryDecision idle first n ret false y := h

theorem RetryRoot.trapReturned [Kernel.Proofs.NetworkConfig] (r : RetryRoot idle first n ret (view a))
    (back : TrapSwitchReturn w e (some 0) a 0x20857e c) :
    RetryFrame idle first n ret (view c) ∧
    Retry (roundSlot first n) (retrySp idle) (view c) ∧ c.cpu.GPR[15].setWidth 8 = 1 := by
  have fr : Frame (SysTransition.RetryStack (retrySp idle)) (view a).ram (view c).ram :=
    back.stable.mono fun _ hp => Inputs.stable back.ready.world
      (SysTransition.RetryStack.input (Schedule.retrySp.choice idle) hp)
  have ctx : RetryFrame idle first n ret (view c) := by
    apply r.toRetryFrame.after fr
    intro j hj member
    exact back.keep j hj (by simp at member ⊢; omega)
  have sp : a.cpu.GPR[4] = retrySp idle := r.sp
  exact ⟨ctx,⟨back.pc,ctx.off,Schedule.retrySp.choice idle,back.sp.trans (by rw [sp])⟩,
    by rw [back.keep 15 (by decide) (by decide)]; exact r.bit⟩

theorem retryStackInputs (idle : Bool) : Inside Inputs (retrySp idle) 8 := by
  cases idle <;> simp [retrySp] <;> direct_bounds

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser CheckedTick PeerImage PeerReply)
open SlotModel.Schedule (RetryAt ScanWords scanBP scanTop stateWord RetryOutside retrySp
  roundSlot RetryFrame RetryRoot RetryDecision)
open SlotModel.SysTransition (ControlStep RestoreRoot RetryWords Retry)
open SlotModel.FaultDispatch (SurvivorBytes RetryApproach retryStackInputs)
open Kernel.Proofs.Direct.Schedule (TrapSwitchCheck TrapSwitchReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

end Kernel.Proofs.Direct.RunGuardCold
