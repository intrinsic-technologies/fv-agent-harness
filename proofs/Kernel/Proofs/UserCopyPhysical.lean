import Kernel.Proofs.UserCopySites
import Kernel.Proofs.AssemblyQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (ParkLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t : Nat} {V Z : Resume.Post}

abbrev PhysicalTick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  WithBoundary e sig b (NetRun.DenialVisit.PhysicalTick H w e sig b)

def PhysicalPlan (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (a : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (PhysicalTick H w e sig b) n k a V

theorem PhysicalPlan.after (head : PhysicalPlan H w e sig b Z t x)
    (next : ∀ {l y}, Z l y → PhysicalPlan H w e sig b V l y) :
    PhysicalPlan H w e sig b V t x := by
  obtain ⟨n,pos,path⟩ := head
  have tail : ∀ {l y}, Z l y → ∃ m, Resume.PlanCost e sig (PhysicalTick H w e sig b) m l y V := by
    intro l y out
    obtain ⟨m,_,plan⟩ := next out
    exact ⟨m,plan⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable path tail
  exact ⟨n+m,by omega,plan⟩

def QueueRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    QueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

def QueueTrap : Prop :=
  ∀ {w e sig b k i}, PhysicalEntry ServiceVisits w e sig b k i →
    UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1)) →
    QueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

def QueueTail (stop : RowPost) : Prop :=
  ∀ {w e sig b k i l y}, AtCut VisitInvariant w e sig b k l y →
    stop w e sig b k i l y → Transfer (traceWith e sig b) k l → ParkLocal (traceWith e sig b) l y →
    QueueCut e sig b l y →
    PhysicalPlan VisitInvariant w e sig b (fun r f =>
      Scanned w e sig b k r f ∧ ParkLocal (traceWith e sig b) r f ∧ QueueCut e sig b r f) l y

theorem PhysicalEntry.cut {v : Fin 16} (ent : NetRun.DenialVisit.PhysicalEntry H w e sig b k v)
    {l y} (path : Span e sig (PhysicalTick H w e sig b) (k+1) (traceWith e sig b (k+1)) l y) :
    AtCut H w e sig b k l y :=
  ent.cut (path.map fun _ _ _ _ _ s => s.1)

end Kernel.Proofs.Direct.CopyGuard
