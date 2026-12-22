import Kernel.Proofs.KeyHandoff

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

def GuardCheck (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y _ => Guarded e (raiseSignal (sig k) x) ∧
    Frame bootScratch.contains x.cpu.external y.cpu.external

def KernelPath (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (x : PlatformState) : Prop :=
  Resume.PrefixPlan e sig (GuardCheck e sig) k x (fun _ y => y.cpu.CPL = 3)

theorem KernelPath.bind (plan : Resume.PrefixPlan e sig P k x Z)
    (check : ∀ {t a c out}, Edge e sig t a c out → P t a c out → GuardCheck e sig t a c out)
    (next : ∀ {t c}, Span e sig P k x t c → Z t c → KernelPath e sig t c) :
    KernelPath e sig k x :=
  (plan.history.map fun _ _ _ _ edge p => check edge p).bind fun out => next out.1 out.2

theorem KernelPath.guarded (plan : Resume.PrefixPlan e sig (withGuard e sig P) k x Z)
    (next : ∀ {t c}, Span e sig P k x t c → Z t c → KernelPath e sig t c) :
    KernelPath e sig k x :=
  KernelPath.bind plan (fun _ p => p.2) fun path out =>
    next (path.map fun _ _ _ _ _ p => p.1) out

theorem Visited.latest (past : Visited e sig b k) :
    ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 ∧
      ∀ t, j < t → t ≤ k → (traceWith e sig b t).cpu.CPL ≠ 3 := by
  induction k with
  | zero =>
    obtain ⟨j,le,user⟩ := past
    exact ⟨j,le,user,fun _ lt hi => by omega⟩
  | succ k ih =>
    by_cases now : (traceWith e sig b (k+1)).cpu.CPL = 3
    · exact ⟨_,Nat.le_refl _,now,fun _ lt hi => by omega⟩
    obtain ⟨j,le,user⟩ := past
    have before : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le fun eq =>
      now (by subst j; exact user))
    obtain ⟨l,lo,old,last⟩ := ih ⟨j,before,user⟩
    refine ⟨l,Nat.le_succ_of_le lo,old,?_⟩
    intro t lt hi
    rcases Nat.lt_or_eq_of_le hi with less | rfl
    · exact last t lt (Nat.le_of_lt_succ less)
    · exact now

variable [Kernel.Proofs.NetworkConfig]

theorem KernelPath.atTick (path : KernelPath e sig (j+1) (traceWith e sig b (j+1)))
    (atK : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) (edge : Edge e sig k x y o)
    (lt : j < k) (last : ∀ t, j < t → t ≤ k → (traceWith e sig b t).cpu.CPL ≠ 3) :
    GuardCheck e sig k x y o := by
  have proof : Resume.PrefixPlan e sig (withGuard e sig (fun _ _ _ _ => True))
      (j+1) (traceWith e sig b (j+1)) (fun _ y => y.cpu.CPL = 3) :=
    Resume.PrefixPlan.map path fun _ _ _ _ _ g => ⟨trivial,g⟩
  exact inside_plan atK edge proof ⟨rfl,lt,fun t lo hi => last t lo hi⟩

theorem Interior.ofUser (run : InductiveRun Assembly.ExecutionInvariant)
    (launch : ∀ {w e sig b j x i}, RunSecurity.At Assembly.ExecutionInvariant w e sig b j x →
      Assembly.User w e sig b j x i → CoveredPrefix e sig b (j+1) →
      KernelPath e sig (j+1) (traceWith e sig b (j+1))) : Interior := by
  intro w e sig b k x y o _ _ _ atK since _ _ edge tick
  obtain ⟨j,le,user,last⟩ := since.visited.latest
  have lt : j < k := Nat.lt_of_le_of_ne le fun eq => by
    subst j
    rw [atK.state,tick.kernel] at user
    contradiction
  have atJ := RunSecurity.atTrace run atK.boot (atK.covered.mono le)
  obtain ⟨i,src⟩ := at_user atJ user
  have path := launch atJ src (atK.covered.mono lt)
  exact path.atTick atK edge lt last

theorem restore_prefix (plan : Resume.PlanCost e sig
    (fun k x y o => Clean e sig k x y o ∧ x.cpu.CPL = 0) n j a (RestoreCut w e sig b)) :
    Resume.PrefixPlan e sig (fun _ x _ _ => x.cpu.CPL = 0) j a (RestoreCut w e sig b) :=
  plan.toPrefix.map fun _ _ _ _ _ p => p.2

end Kernel.Proofs.Direct.KeyHandoff
