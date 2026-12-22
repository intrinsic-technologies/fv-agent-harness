import Kernel.Proofs.PlanHistory
import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.ResumeRoundTrip

namespace Kernel.Proofs.Registry.PC
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxHeartbeats 300000

def skip (a : PlatformState) : Prop :=
  a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc

def protect (P : Check) : Check := fun i a c o => P i a c o ∧ skip a

def Before (s : TraceStates) (i : Nat) : Prop := ∀ k < i, skip (s k)

variable {s : TraceStates} {i j : Nat} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {P : Check} {R : Resume.Post} {n : Nat} {o r : StepObs}
  {w : World.InitialWorld}

theorem Before.zero : Before s 0 := fun _ lt => (Nat.not_lt_zero _ lt).elim

theorem Before.succ (h : Before s i) (clear : skip (s i)) : Before s (i+1) := by
  intro k lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hl | rfl
  · exact h k hl
  · exact clear

theorem Before.roles (h : Before s i) (u : Fin 16) :
    Transport.notReplaced FsRun.lm s i u :=
  fun k lt _ eq => (h k lt eq).elim

theorem Before.through (h : Before (traceWith e sig b) i)
    (state : traceWith e sig b i = a) (covered : CoveredPrefix e sig b i)
    (path : Span e sig (protect P) i a j c) : Before (traceWith e sig b) j := by
  intro k lt
  rcases Nat.lt_or_ge k i with early | late
  · exact h k early
  · exact ((path.traced state covered).2.2 k late lt).2

theorem retain (path : Resume.PlanCost e sig (protect P) n i a R)
    (h : Before (traceWith e sig b) i) (state : traceWith e sig b i = a)
    (covered : CoveredPrefix e sig b i) :
    Resume.PlanCost e sig P n i a (fun j c => R j c ∧ Before (traceWith e sig b) j) := by
  apply (path.history.map (Q := P) (fun _ _ _ _ _ h => h.1)).weaken
  rintro _ _ ⟨span,_,post⟩
  exact ⟨post,h.through state covered span⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem detour (trip : Resume.RoundTrip w e sig i a d c o r) (no : skip a)
    (entry : P i a d o) (exit : P (i+1) d c r) :
    Resume.Detour e sig (protect P) i a (i+2) c := by
  refine trip.detour ⟨entry,no⟩ ⟨exit,?_⟩
  unfold skip
  rw [trip.delivery.rip]
  decide

end Kernel.Proofs.Registry.PC
