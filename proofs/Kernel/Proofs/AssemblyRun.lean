import Kernel.Proofs.Assembly
import Kernel.Proofs.BootContinuationRun
import Kernel.Proofs.RunReplay
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

def Advance (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  BootPair.ModelReplay w e sig k x ∧
    (UserGap e (raiseSignal (sig k) x) ∨
      ∃ y o, Edge e sig k x y o ∧ RunEdge w e sig k x y o ∧ RunControl y ∧
        Active w e sig b (k+1) y)

abbrev Here := Resume.Boundary (RunPrefix Active)

def Steps : Prop :=
  ∀ {w e sig b k x}, Here w e sig b k x → Stop w e sig b k x → Advance w e sig b k x

theorem Segment.read (p : Segment w e sig b i a Z)
    (d : RunNmi.During e sig b i a 0 Z k) (cov : CoveredPrefix e sig b k) :
    let u := traceWith e sig b k
    let v := traceWith e sig b (k+1)
    let o := obsWith e sig b k
    Edge e sig k u v o ∧ Tick w e sig b k u v o := by
  have path := p.plan.traceThrough d.entry (cov.mono d.le) (Nat.le_succ_of_le d.le)
    (fun j lo hi _ => d.unfinished j lo (Nat.le_of_lt_succ hi))
  exact path.2.2 k d.le (Nat.lt_succ_self _)

theorem Segment.advance (p : Segment w e sig b i a Z)
    (d : RunNmi.During e sig b i a 0 Z k) (cov : CoveredPrefix e sig b k)
    (atX : traceWith e sig b k = x) : Advance w e sig b k x := by
  subst x
  obtain ⟨edge,tick⟩ := p.read d cov
  refine ⟨tick.replay,.inr ⟨_,_,edge,tick.step,?_⟩⟩
  rcases d.next with more | ⟨_,done⟩
  · have look := (p.read more (edge.actual rfl cov).1).2
    exact ⟨look.control,.during p more rfl⟩
  · obtain ⟨ctrl,stop⟩ := p.finish done
    exact ⟨ctrl,.stop stop⟩

theorem initial (_ : Booted pin w e b) (out : RunCold.Exit w e sig b k) :
    Active w e sig b k (traceWith e sig b k) :=
  .stop (.paging out)

theorem Steps.advance (s : Steps) (h : Here w e sig b k x) : Advance w e sig b k x := by
  cases h.inv.2 with
  | stop z => exact s h z
  | during p d eq => exact p.advance d h.covered eq

theorem Steps.rules (s : Steps) : RunRules (RunCold.InPhase Active) :=
  RunCold.attach initial (fun h => (s.advance h).2)

theorem Steps.replay (s : Steps) {m : GrubBoot.State} {source : PlatformEnv}
    {start : PlatformState} (hb : Booted pin w e b) : BootPair.Rules w m source e start b :=
  BootPair.rulesOfRun s.rules (fun h => (s.advance h).1) hb

end Kernel.Proofs.Direct.Assembly
