import Kernel.Proofs.Direct
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Relation := Nat → PlatformState → PlatformState → Prop
abbrev Observe := Nat → StepObs → StepObs → Prop

structure Simulation (e : PlatformEnv) (b : PlatformState) (f : PlatformEnv) (c : PlatformState)
    (sig : SignalSchedule) (R : Relation) (O : Observe) : Prop where
  start : R 0 b c
  gap : ∀ {k}, CoveredPrefix e sig b k → CoveredPrefix f sig c k →
    R k (traceWith e sig b k) (traceWith f sig c k) →
    (UserGap e (steppedWith e sig b k) ↔ UserGap f (steppedWith f sig c k))
  step : ∀ {k}, CoveredPrefix e sig b k → CoveredPrefix f sig c k →
    R k (traceWith e sig b k) (traceWith f sig c k) →
    ∀ {x o}, Kernel.Proofs.Checked.Platform.step e (steppedWith e sig b k) = .next x o →
    ∃ y p, Kernel.Proofs.Checked.Platform.step f (steppedWith f sig c k) = .next y p ∧ O k o p ∧ R (k+1) x y

variable {w v : InitialWorld} {e f : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {R : Relation} {O : Observe} {n k : Nat}

theorem Simulation.boundary (sim : Simulation e b f c sig R O)
    (hs : BoundarySafety e sig b) (hc : CoveredPrefix e sig b n) :
    MatchedBoundary e b f c sig n ∧ R n (traceWith e sig b n) (traceWith f sig c n) := by
  induction n with
  | zero => exact ⟨⟨covered_zero,sim.gap hc covered_zero sim.start⟩,sim.start⟩
  | succ n ih =>
    have prev := hc.mono (Nat.le_succ n)
    obtain ⟨⟨hr,_⟩,r⟩ := ih prev
    obtain ⟨y,p,next,_,r'⟩ := sim.step prev hr r (next_actual (next_of_coverage hs n hc))
    have hr' := covered_succ_iff.mpr
      ⟨hr,fun gap => gap.not_retires ⟨y,p,next⟩⟩
    rw [← (next_trace next).1] at r'
    exact ⟨⟨hr',sim.gap hc hr' r'⟩,r'⟩

theorem Simulation.observation (sim : Simulation e b f c sig R O)
    (hs : BoundarySafety e sig b) (hc : CoveredPrefix e sig b (k+1)) :
    O k (obsWith e sig b k) (obsWith f sig c k) := by
  have prev := hc.mono (Nat.le_succ k)
  obtain ⟨⟨hr,_⟩,r⟩ := sim.boundary hs prev
  obtain ⟨y,p,next,obs,_⟩ := sim.step prev hr r (next_actual (next_of_coverage hs k hc))
  rw [(next_trace next).2.1]
  exact obs

theorem Simulation.run (sim : Simulation e b f c sig R O)
    (hs : BoundarySafety e sig b) (hc : CoveredPrefix e sig b n) :
    MatchedBoundary e b f c sig n ∧
    (∀ k < n, O k (obsWith e sig b k) (obsWith f sig c k)) ∧
    ∀ k ≤ n, R k (traceWith e sig b k) (traceWith f sig c k) :=
  ⟨(sim.boundary hs hc).1,fun _ hk => sim.observation hs (hc.mono hk),
    fun _ hk => (sim.boundary hs (hc.mono hk)).2⟩

theorem states_of_mem {S : Addr → Prop} (h : StatesAgreeOutside S b c) :
    { b with cpu := {b.cpu with external := c.cpu.external} } = c := by
  obtain ⟨hn,hs,ht,hr,hcpu,_⟩ := h
  change PlatformState.mk _ _ _ _ _ = _
  rw [hcpu,hn,hs,ht,hr]

theorem pair_signal {S : Addr → Prop} (h : StatesAgreeOutside S b c) (s : Option AsyncSignal) :
    StatesAgreeOutside S (raiseSignal s b) (raiseSignal s c) := by
  obtain ⟨hn,hs,ht,hr,hcpu,hm⟩ := h
  rcases s with _ | (_ | _) <;> refine ⟨hn,hs,ht,hr,?_,hm⟩
  · exact hcpu
  · exact congrArg (raiseCpuSignal (some .nmi)) hcpu
  · rename_i v
    exact congrArg (raiseCpuSignal (some (.interrupt v))) hcpu

end Kernel.Proofs.Direct
