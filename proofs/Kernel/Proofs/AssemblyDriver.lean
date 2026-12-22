import Kernel.Proofs.AssemblyRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

variable {S : Invariant}

inductive Focus (S : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  | stopped : S w e sig b k x → Stop w e sig b k x → Focus S w e sig b k x
  | inside {i : Nat} {a : PlatformState} {Z : Resume.Post} : Segment w e sig b i a Z →
      (∀ {j c}, Z j c → S w e sig b j c) →
      RunNmi.During e sig b i a 0 Z k → traceWith e sig b k = x → Focus S w e sig b k x

def Move (S : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  BootPair.ModelReplay w e sig k x ∧
    (UserGap e (raiseSignal (sig k) x) ∨
      ∃ y o, Edge e sig k x y o ∧ RunEdge w e sig k x y o ∧ RunControl y ∧
        Focus S w e sig b (k+1) y)

structure Driver (S : Invariant) : Prop where
  start : ∀ {w e sig b k}, Booted pin w e b → RunCold.Exit w e sig b k →
    S w e sig b k (traceWith e sig b k)
  step : ∀ {w e sig b k x}, Here w e sig b k x → S w e sig b k x →
    Stop w e sig b k x → Move S w e sig b k x

theorem Focus.active (f : Focus S w e sig b k x) : Active w e sig b k x := by
  cases f with
  | stopped _ z => exact .stop z
  | inside seg _ d eq => exact .during seg d eq

theorem Move.during (p : Segment w e sig b i a Z)
    (finish : ∀ {j c}, Z j c → S w e sig b j c)
    (d : RunNmi.During e sig b i a 0 Z k) (cov : CoveredPrefix e sig b k)
    (atX : traceWith e sig b k = x) : Move S w e sig b k x := by
  subst x
  obtain ⟨edge,tick⟩ := p.read d cov
  refine ⟨tick.replay,.inr ⟨_,_,edge,tick.step,?_⟩⟩
  rcases d.next with more | ⟨_,done⟩
  · have look := (p.read more (edge.actual rfl cov).1).2
    exact ⟨look.control,.inside p finish more rfl⟩
  · obtain ⟨ctrl,stop⟩ := p.finish done
    exact ⟨ctrl,.stopped (finish done) stop⟩

theorem Move.prefix (h : Here w e sig b k x)
    (path : Resume.PrefixPlan e sig P i a Z)
    (check : ∀ t u v o, Edge e sig t u v o → P t u v o → Tick w e sig b t u v o)
    (finish : ∀ {j c}, Z j c → RunControl c ∧ Stop w e sig b j c ∧ S w e sig b j c)
    (atA : traceWith e sig b i = a) (le : i ≤ k)
    (pending : ∀ j, i ≤ j → j ≤ k → ¬ Z j (traceWith e sig b j)) :
    Move S w e sig b k x := by
  have seg : Segment w e sig b i a Z :=
    ⟨path.map check,fun z => ⟨(finish z).1,(finish z).2.1⟩⟩
  exact .during seg (fun z => (finish z).2.2) ⟨atA,le,pending⟩ h.covered h.atIndex

theorem Move.plan (h : Here w e sig b k x)
    (p : Resume.PlanCost e sig P n k x Z) (pos : 0 < n)
    (check : ∀ t u v o, Edge e sig t u v o → P t u v o → Tick w e sig b t u v o)
    (finish : ∀ {j c}, Span e sig P k x j c → k+n ≤ j → Z j c →
      RunControl c ∧ Stop w e sig b j c ∧ S w e sig b j c) :
    Move S w e sig b k x := by
  apply Move.prefix h p.history.toPrefix check _ h.atIndex (Nat.le_refl _)
  · rintro j _ hi ⟨_,lo,_⟩
    omega
  · rintro j c ⟨pre,lo,out⟩
    exact finish pre lo out

theorem Move.loop (h : Here w e sig b k x)
    (p : Resume.PrefixPlan e sig P k x (fun _ _ => False))
    (check : ∀ t u v o, Edge e sig t u v o → P t u v o → Tick w e sig b t u v o) :
    Move S w e sig b k x :=
  .prefix h p check (fun no => no.elim) h.atIndex (Nat.le_refl _) (fun _ _ _ => id)

theorem Driver.advance (d : Driver S)
    (p : Resume.Boundary (RunPrefix (Focus S)) w e sig b k x) : Move S w e sig b k x := by
  have cur : Here w e sig b k x :=
    ⟨p.boot,p.covered,p.atIndex,⟨p.inv.1,p.inv.2.active⟩,p.intact,p.cfg⟩
  cases p.inv.2 with
  | stopped s stop => exact d.step cur s stop
  | inside seg done t eq => exact .during seg done t p.covered eq

theorem Driver.strong (d : Driver S) : RunRules (RunCold.InPhase (Focus S)) :=
  RunCold.attach (fun hb out => .stopped (d.start hb out) (.paging out))
    (fun p => (d.advance p).2)

theorem Driver.atIndex (d : Driver S) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (eq : traceWith e sig b k = x) :
    Resume.Boundary (RunPrefix (RunCold.InPhase (Focus S))) w e sig b k x := by
  subst x
  exact Resume.Boundary.of_run d.strong.run hb cov

theorem Driver.rules (d : Driver S) : RunRules (RunCold.InPhase Active) := by
  constructor
  · intro w e b hb sig
    exact (d.strong.init hb sig).imp_right Focus.active
  · intro w e sig b k x p
    refine (d.strong.advance (d.atIndex p.boot p.covered p.atIndex)).imp_right ?_
    rintro ⟨u,o,edge,run,ctrl,next⟩
    exact ⟨u,o,edge,run,ctrl,next.imp_right Focus.active⟩

theorem Driver.replay (d : Driver S) {m : GrubBoot.State} {source : PlatformEnv}
    {start : PlatformState} (hb : Booted pin w e b) : BootPair.Rules w m source e start b :=
  BootPair.rulesOfRun d.strong (fun p => (d.advance p).1) hb

theorem Driver.run (d : Driver S) : InductiveRun ExecutionInvariant := d.rules.run

end Kernel.Proofs.Direct.Assembly
