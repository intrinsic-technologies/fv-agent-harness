import Kernel.Proofs.KeyHandoffStops

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k : Nat} {o : StepObs}
  {P : Check} {Z : Resume.Post}

def RemainingAttempts : Prop :=
  ∀ {w e sig b k x i}, RunSecurity.At Assembly.ExecutionInvariant w e sig b k x →
    Assembly.User w e sig b k x i → UserRun.Remaining i e (raiseSignal (sig k) x) →
    UserRun.Attempt w e sig k x i

theorem RemainingAttempts.atUser (rest : RemainingAttempts)
    (h : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) (src : Assembly.User w e sig b k x i) :
    UserRun.Attempt w e sig k x i := by
  rcases src.cpu.checkCases h src.system.tables with done | pending
  · exact done.attempt
  · exact rest h src pending

def Interior : Prop :=
  ∀ {w e sig b k x y o j a Z}, RunSecurity.At Assembly.ExecutionInvariant w e sig b k x →
    Since w e sig b k x → Assembly.Segment w e sig b j a Z →
    RunNmi.During e sig b j a 0 Z k → Edge e sig k x y o →
    Assembly.Tick w e sig b k x y o →
    Guarded e (raiseSignal (sig k) x) ∧ Frame bootScratch.contains x.cpu.external y.cpu.external

theorem inside_plan (h : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x)
    (edge : Edge e sig k x y o) (plan : Resume.PrefixPlan e sig (withGuard e sig P) j a Z)
    (atTick : RunNmi.During e sig b j a 0 Z k) :
    Guarded e (raiseSignal (sig k) x) ∧ Frame bootScratch.contains x.cpu.external y.cpu.external := by
  have path := plan.traceThrough atTick.entry (h.covered.mono atTick.le)
    (Nat.le_succ_of_le atTick.le)
    (fun t lo hi _ => atTick.unfinished t lo (Nat.le_of_lt_succ hi))
  have step := (path.2.2 k atTick.le (Nat.lt_succ_self _)).2
  obtain ⟨_,post,obs⟩ := edge.actual h.state h.covered
  rw [h.state,post,obs] at step
  exact step.2

theorem Local.assembly (rest : RemainingAttempts) (inside : Interior) : Local Assembly.ExecutionInvariant := by
  constructor
  · intro w e sig b k x h _ user
    obtain ⟨i,src⟩ := at_user h user
    exact ⟨i,src.cpu.ready.slot,rest.atUser h src⟩
  · intro w e sig b k x y o h past kernel edge
    cases past.visited.active h with
    | stop cut =>
      rcases past.visited.stop h cut with ⟨_,src⟩ | privileged
      · exact (kernel src.cpu.ready.slot.user.cpl).elim
      · exact privileged.2 edge
    | during plan pos eq =>
      have tick := (plan.read pos h.covered).2
      obtain ⟨_,post,obs⟩ := edge.actual h.state h.covered
      rw [eq,post,obs] at tick
      exact inside h past plan pos edge tick

end Kernel.Proofs.Direct.KeyHandoff
