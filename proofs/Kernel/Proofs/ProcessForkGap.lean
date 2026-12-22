import Kernel.Proofs.ProcessForkIdle
import Kernel.Proofs.PrefixPlanBasic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal AnswerReady)
open Kernel.Proofs.Direct.ProcessRun (lm field free_not_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y : PlatformState} {j k l m d : Nat} {p q : Fin 16} {r : Addr}

abbrev ShrinkSegment (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j m : Nat) (x : PlatformState) :=
  Kernel.Proofs.ForkShrink.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalPlan
    VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b j l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) m x

theorem ShrinkAtCut.through (cut : ShrinkAtCut VisitInvariant w e sig b j m x)
    (seen : ∃ u ≤ m, (traceWith e sig b u).cpu.CPL = 3)
    (path : Span e sig (ShrinkPhysicalTick VisitInvariant w e sig b) m x l y) :
    ShrinkAtCut VisitInvariant w e sig b j l y :=
  Kernel.Proofs.ForkShrink.Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.advanceSeen cut seen path

theorem shrinkThrough (cut : ShrinkAtCut VisitInvariant w e sig b j m x)
    (seen : ∃ u ≤ m, (traceWith e sig b u).cpu.CPL = 3)
    (seg : ShrinkSegment w e sig b j m x) (lo : m ≤ k)
    (priv : ∀ u, m ≤ u → u ≤ k → (traceWith e sig b u).cpu.CPL = 0) :
    Shrinking (traceWith e sig b) k := by
  suffices ∀ fuel : Nat, k < m + fuel → Shrinking (traceWith e sig b) k from
    this (k+1) (by omega)
  intro fuel
  induction fuel generalizing j m x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨n,pos,plan⟩ := seg
    rcases plan.history.toPrefix k lo with ⟨l,y,path,le,_,len,⟨arrive,_⟩,prior,queue⟩ | ⟨y,path⟩
    · have now := cut.through seen path
      have act := now.actual
      subst y
      obtain ⟨u,early,user⟩ := seen
      have seen' : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 := ⟨u,by omega,user⟩
      rcases arrive with ⟨_,_,next⟩ | ⟨kernel,_,poll⟩
      · exact absurd ((priv l (by omega) le).symm.trans next.user.cpu.ready.slot.user.cpl)
          (by decide)
      have start : ShrinkAtCut VisitInvariant w e sig b l l (traceWith e sig b l) :=
        ⟨now.boot,Nat.le_refl _,rfl,now.covered,now.balance,now.clock,now.pid,now.held,now.extra⟩
      have again := Kernel.Proofs.ForkShrink.Kernel.Proofs.Direct.NetRun.DenialVisit.forkIdle
        start kernel ⟨poll,prior,queue⟩
      exact ih start seen' again le (fun v low high => priv v (by omega) high) (by omega)
    · obtain ⟨u,early,user⟩ := seen
      exact (cut.through ⟨u,early,user⟩ path).pid ⟨u,by omega,user⟩

theorem noBirthAfterAnswer (cut : AtCut VisitInvariant w e sig b j m x)
    (ready : AnswerReady w e sig b (UserResources w) p r m x)
    (old : Transfer (traceWith e sig b) j m) (prior : ParkLocal (traceWith e sig b) m x)
    (queue : QueueCut e sig b m x) (seed : Shrinking (traceWith e sig b) m)
    (priv : ∀ u, j < u → u ≤ d+1 → (traceWith e sig b u).cpu.CPL = 0)
    (jm : j < m) (free : field (traceWith e sig b d) q lm.procStateOff = 0)
    (live : Transport.live lm (traceWith e sig b (d+1)) q) : d < m := by
  apply Nat.lt_of_not_ge
  intro ge
  have here : ShrinkAtCut VisitInvariant w e sig b j m x :=
    ⟨cut.boot,cut.order,cut.actual,cut.covered,cut.balance,cut.clock,fun _ => seed,cut.held,cut.extra⟩
  have first := Kernel.Proofs.ForkShrink.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueTail.answer
    (i := p) here ⟨r,ready⟩ old prior queue
  have plan : ShrinkSegment w e sig b j m x :=
    Kernel.Proofs.ForkShrink.Kernel.Proofs.Direct.RunGuardCold.finishScanQueue
      (fun path => here.through ready.seen path) first
  have last := shrinkThrough (k := d+1) here ready.seen plan (by omega)
    (fun u low high => priv u (by omega) high)
  exact free_not_live free (last d rfl q live)

end Kernel.Proofs.Direct.NetRun.DenialVisit
