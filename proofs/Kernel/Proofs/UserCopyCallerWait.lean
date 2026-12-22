import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyCallerWaitPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem _root_.Kernel.Proofs.Direct.CopyGuard.waitParkCaseTypedSKeep {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
    {idle flag : Bool} {first n k j : Nat}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24)
    (slot : roundSlot first n ≠ 0 ∨ (Kill.pidWord (view a).ram (roundSlot first n) = 1 ∧
      ∀ v : Fin 16, Kill.stateWord (view a).ram v ≠ 0 → Kill.parentWord (view a).ram v ≠ 1)) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig (roundSlot first n) (WaitParkTickS w e sig b (roundSlot first n))) m j a
      (fun l c => RunGuardCold.ParkReturn w e sig b u ret idle flag 24 j a m l c ∧
        Frame (Kept0 (retrySp idle) a.cpu.external) a.cpu.external c.cpu.external) :=
  guardedWaitParkCaseTypedSKeep (CopyGuard.Caller.trap (Trap.handler h.facts.boot.2.1))
    h nr slot

end Kernel.Proofs.Direct.SlotModel.SysTransition
