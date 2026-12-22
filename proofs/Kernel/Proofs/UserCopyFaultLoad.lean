import Kernel.Proofs.UserCopyFaultInstall
import Kernel.Proofs.UserCopyFaultArrival
import Kernel.Proofs.UserCopyFaultReap

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

copy_plain_replay Kernel.Proofs.CopyFault [
  Kernel.Proofs.Direct.RunGuardCold.TrapFailure.nextWaitingQueue =>
    Kernel.Proofs.CopyReap.Kernel.Proofs.Direct.RunGuardCold.TrapFailure.nextWaitingQueue
] in Kernel.Proofs.Direct.RunGuardCold.WaitingScan.levelQueue

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut VisitInvariant ServiceCut QueueCut)
open CopyGuard (PhysicalPlan)
open SlotModel.Schedule (stateWord LoadSite)
open SlotModel.FaultDispatch (Context)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z : PlatformState} {q : Nat} {v : Fin 16} {ret : Addr}

theorem checkedLoadBelow (n : Nat) : ∀ {start q : Nat} {z : PlatformState} {ret : Addr} {v : Fin 16},
    alive z < n → WaitingScan w e sig b q z none ret → (ret = 0x20749b ∨ ret = 0x2071d0) →
    Context w e z → LoadSite v z → memLoad z.cpu.external 0x123ff48 64 = ret →
    stateWord z.cpu.external v = 1 → AtCut VisitInvariant w e sig b start q z →
    ServiceCut (traceWith e sig b) q → RankedVisitInputs z → QueueCut e sig b q z →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b z q 16 l y ∧ QueueCut e sig b l y) q z := by
  induction n with
  | zero => intro _ _ _ _ _ lt; exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro start q z ret v lt h allowed ctx loc outer active cut svc ready queue
    obtain ⟨m,pos,known⟩ := Kernel.Proofs.CopyFault.Kernel.Proofs.Direct.RunGuardCold.WaitingScan.levelQueue h allowed ctx loc outer active svc ready queue
    have lifted := (loadFacts.checkedPlan cut h.seen h.common.device h.registered h.common.roles known).history
    obtain ⟨c,joined⟩ := Cost.bindVariable lifted (S := fun l y =>
      ParkLocalNext w e sig b z q 16 l y ∧ QueueCut e sig b l y) (by
      rintro l y ⟨span,_,⟨post,svcL,readyY⟩,qY⟩
      rcases post with done | ⟨u,less,scan,ctx',loc',word',run',transfer⟩
      · exact ⟨0,.here ⟨⟨done,svcL,readyY⟩,qY⟩⟩
      have cut' := cut.advanceSeen h.seen (span.map fun _ _ _ _ _ s => s.1)
      obtain ⟨c,_,tail⟩ := ih (by omega) scan (.inr rfl) ctx' loc' word' run' cut' svcL readyY qY
      refine ⟨c,tail.history.weaken ?_⟩
      rintro l' y' ⟨_,lo',⟨ans,svc',ready'⟩,q'⟩
      exact ⟨⟨transfer (by omega) ans,svc',ready'⟩,q'⟩)
    exact ⟨m+c,by omega,joined⟩

theorem _root_.Kernel.Proofs.Direct.CopyGuard.faultLoadQueue {start : Nat} (h : WaitingScan w e sig b q z none ret)
    (cut : AtCut VisitInvariant w e sig b start q z) (svc : ServiceCut (traceWith e sig b) q)
    (ready : RankedVisitInputs z) (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e z)
    (loc : LoadSite v z) (outer : memLoad z.cpu.external 0x123ff48 64 = ret)
    (run : stateWord z.cpu.external v = 1) (queue : QueueCut e sig b q z) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b z q 16 l y ∧ QueueCut e sig b l y) q z :=
  checkedLoadBelow (alive z + 1) (Nat.lt_succ_self _) h allowed ctx loc outer run cut svc ready queue

end Kernel.Proofs.Direct.RunGuardCold
