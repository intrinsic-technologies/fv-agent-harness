import Kernel.Proofs.UserFaultBackwards
import Kernel.Proofs.UserFaultOrphan
import Kernel.Proofs.PrefixPlanBasic
import Kernel.Proofs.UserFaultCleanupControl

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (OrphanEntry releaseCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig alt : SignalSchedule}
  {b c d : PlatformState} {k j l n : Nat} {s i : Fin 16} {a ret : Addr} {P : Check}

namespace ReturnPC

theorem elapsed (h : Span e sig P k b j c) : k ≤ j :=
  h.fold (fun t _ => k ≤ t) (Nat.le_refl _) fun _ _ _ _ le _ _ => Nat.le_succ_of_le le

variable [Kernel.Proofs.NetworkConfig]

theorem pair (real : Span e sig (CleanupStep w e sig) k b j c)
    (aux : Span e alt (ControlledCleanup w e alt) k b j d)
    (same : ∀ t, t < j → sig t = alt t) :
    c = d ∧ Span e sig (ControlledCleanup w e sig) k b j c := by
  induction real generalizing d with
  | zero =>
    cases aux with
    | zero => exact ⟨rfl,.zero _ _⟩
    | snoc pre _ _ => have := elapsed pre; omega
  | @snoc t x y o pre edge step ih =>
    cases aux with
    | zero => have := elapsed pre; omega
    | snoc earlier other hit =>
      obtain ⟨eq,path⟩ := ih earlier fun u hu => same u (Nat.lt_succ_of_lt hu)
      have ctrl := hit.2
      unfold Edge at other
      rw [← eq,← same t (Nat.lt_succ_self _)] at other
      exact ⟨(PlatformStepResult.next.inj (edge.symm.trans other)).1,
        path.snoc edge ⟨step,eq.symm ▸ ctrl⟩⟩

end ReturnPC

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
