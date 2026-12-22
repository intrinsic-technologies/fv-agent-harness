import Kernel.Proofs.FamilyVectorsPollReap

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def QueueKept (p : Addr) : Prop :=
  RunGuardCold.ReapStable p ∨ Window 0x62a9e4 8 p

theorem queue_kept1 {t : Addr} {i : Fin 16} (st : Stack t) {p : Addr} (hp : QueueKept p) :
    RetryPollKept t i p := by
  rcases hp with old | hp
  · exact reap_retryPollKept st old
  unfold Window at hp
  exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

open Lean Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.Borrow.Poll
  let plans : List (Name × Name) := [
    (``Stage.finishReap, dst ++ `Stage.finishQueue),
    (``pollStrongZeroDeniedXZR, dst ++ `pollQueueZeroDenied),
    (``pollStrongZeroNicXZR, dst ++ `pollQueueZeroNic),
    (``pollStrongZeroXZR, dst ++ `pollQueueZero),
    (``pollStrongNonzeroSR, dst ++ `pollQueueNonzero),
    (``pollStrongSlotSR, dst ++ `pollQueueSlot),
    (``Kernel.Proofs.Direct.SlotModel.SysTransition.pollServiceParkReap, dst ++ `pollServiceQueue)]
  let changes := [(``RunGuardCold.ReapStable, ``QueueKept), (``reap_retryPollKept, ``queue_kept1)] ++ plans
  let widen := fun (e : Expr) => e.replace fun t =>
    match t with
    | .const n us =>
      match changes.find? (fun pair => pair.1 == n) with
      | some (_, target) => some (.const target us)
      | none => none
    | _ => none
  for (src, target) in plans do
    let env ← getEnv
    let some (.thmInfo th) := env.find? src | throwError "Missing poll proof {src}"
    let type := widen th.type
    if type == th.type then throwError "Expected a reap frame in {src}"
    liftCoreM (addDecl (.thmDecl {
      name := target
      type := type
      value := widen th.value
      levelParams := th.levelParams }))

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
