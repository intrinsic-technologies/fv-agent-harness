import Kernel.Proofs.AssemblyPhysicalHeads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t : Nat} {V Z : Resume.Post}

theorem AtCut.advanceSeen (init : AtCut H w e sig b k t x)
    (seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3) {l y}
    (path : Span e sig (PhysicalTick H w e sig b) t x l y) :
    AtCut H w e sig b k l y := by
  have result : AtCut H w e sig b k l y ∧ t ≤ l := by
    refine path.fold (fun r z => AtCut H w e sig b k r z ∧ t ≤ r) ⟨init,Nat.le_refl _⟩ ?_
    rintro r a c o ⟨cur,le⟩ edge tick
    obtain ⟨cov,atC,_⟩ := edge.actual cur.actual cur.covered
    obtain ⟨j,lt,user⟩ := seen
    have prior : ∃ j ≤ r, (traceWith e sig b j).cpu.CPL = 3 := ⟨j,Nat.le_trans lt le,user⟩
    have moved := tick.carry ⟨cur.held,cur.extra prior⟩
    exact ⟨⟨cur.boot,Nat.le.step cur.order,atC,cov,cur.balance.advance tick.transport.2,
      tick.clock,fun _ => tick.pid (cur.pid prior),moved.1,fun _ => moved.2⟩,Nat.le.step le⟩
  exact result.1

structure PhysicalStart (H : Invariant) : Prop where
  initial : ∀ {w e sig b d}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d →
    H w e sig b d (traceWith e sig b d)
  user : ∀ {w e sig b k v}, Here w e sig b k (traceWith e sig b k) →
    LaterUser w e sig b k (traceWith e sig b k) v →
    UserRun.Transition w e sig b k (traceWith e sig b k) v (traceWith e sig b (k+1)) (obsWith e sig b k) →
    UserRun.UserEdge w e sig b v k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))
  iret : ∀ {w e sig b k v}, Here w e sig b k (traceWith e sig b k) →
    LaterUser w e sig b k (traceWith e sig b k) v →
    RunNmi.UserRoundTrip v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (traceWith e sig b (k+2))
      (obsWith e sig b k) (obsWith e sig b (k+1)) →
    H w e sig b (k+1) (traceWith e sig b (k+1)) → H w e sig b (k+2) (traceWith e sig b (k+2))

end Kernel.Proofs.Direct.NetRun.DenialVisit
