import Kernel.Proofs.UserCopyPhysical
import Kernel.Proofs.AssemblyRxLive
import Kernel.Proofs.AssemblyLiveReplay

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

abbrev MatchedTick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  WithBoundary e sig b (NetRun.DenialVisit.MatchedTick H w e sig b)

def MatchedPlan (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (a : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (MatchedTick H w e sig b) n k a V

theorem MatchedPlan.after (head : MatchedPlan H w e sig b Z t x)
    (next : ∀ {l y}, Z l y → MatchedPlan H w e sig b V l y) :
    MatchedPlan H w e sig b V t x := by
  obtain ⟨n,pos,path⟩ := head
  have tail : ∀ {l y}, Z l y → ∃ m, Resume.PlanCost e sig (MatchedTick H w e sig b) m l y V := by
    intro l y out
    obtain ⟨m,_,plan⟩ := next out
    exact ⟨m,plan⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable path tail
  exact ⟨n+m,by omega,plan⟩

def LiveQueueRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    LiveQueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

def MatchedRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    LiveQueueCut e sig b k (traceWith e sig b k) →
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

theorem PhysicalPlan.matched (p : PhysicalPlan H w e sig b V k x) :
    MatchedPlan H w e sig b V k x := by
  obtain ⟨d,pos,run⟩ := p
  exact ⟨d,pos,run.map fun _ _ _ _ _ s => ⟨s.1.matched,s.2⟩⟩

theorem LiveQueueRow.matched {test : RowTest} {stop : RowPost}
    (head : LiveQueueRow test stop) : MatchedRow test stop :=
  fun ent req ok q => PhysicalPlan.matched (head ent req ok q)

end Kernel.Proofs.Direct.CopyGuard
