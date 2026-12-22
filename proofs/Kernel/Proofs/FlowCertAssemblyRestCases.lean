import Kernel.Proofs.AssemblySliceCostedCases
import Kernel.Proofs.NicAdminMacRestStep
import Kernel.Proofs.HighCopyDeviceTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def CheckedRest (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  CheckedTick w e sig b k x y o ∧ NicAdmin.Mac.RestTick w e sig b k x y o

def RestCosted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (CheckedRest w e sig b) n k x V

def RestCoverage : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {d t : Nat},
    Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d → d ≤ t → CoveredPrefix e sig b (t+1) →
    (∃ i, (traceWith e sig b t).cpu.CPL = 3 ∧
      UserRun.Checked w e sig b t (traceWith e sig b t) i) ∨
    NicAdmin.Mac.RestTick w e sig b t (traceWith e sig b t)
      (traceWith e sig b (t+1)) (obsWith e sig b t)

structure RestCostedCases (poll : Invariant) : Prop where
  decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  syscall : ∀ {w e sig b k i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k (traceWith e sig b k) i →
    UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → ¬ FreshGetpid i (traceWith e sig b k) →
    RestCosted w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) (traceWith e sig b (k+1))
  fault : ∀ {w e sig b k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y →
    RestCosted w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) y
  idle : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b k →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    poll w e sig b k (traceWith e sig b k) →
    RestCosted w e sig b (VisitAt w e sig b (poll w e sig b)) k (traceWith e sig b k)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n : Nat} {o : StepObs} {P : Check} {V Z : Resume.Post}

theorem CheckedRest.ofQuiet (h : QuietTick w e sig b k x y o) :
    CheckedRest w e sig b k x y o :=
  ⟨h.1,NicAdmin.Mac.RestTick.ofQuietTick h⟩

theorem RestCosted.ofPlan (plan : Resume.PlanCost e sig P n k x Z) (pos : 0 < n)
    (check : ∀ t a c obs, Edge e sig t a c obs → P t a c obs → CheckedRest w e sig b t a c obs)
    (finish : ∀ {j c}, Span e sig P k x j c → k+n ≤ j → Z j c → V j c) :
    RestCosted w e sig b V k x := by
  refine ⟨n,pos,(plan.history.map check).weaken ?_⟩
  rintro j c ⟨path,lo,out⟩
  exact finish path lo out

theorem RestCosted.costed (h : RestCosted w e sig b V k x) : Costed w e sig b V k x := by
  obtain ⟨n,pos,plan⟩ := h
  exact ⟨n,pos,plan.map fun _ _ _ _ _ step => step.1⟩

theorem RestCostedCases.costed {poll : Invariant} (h : RestCostedCases poll) : CostedCases poll := by
  refine ⟨h.decode,?_,?_,?_⟩
  · intro w e sig b k i n ip p src log call other
    exact (h.syscall p src log call other).costed
  · intro w e sig b k x i y o p src eq tr log trap
    exact (h.fault p src eq tr log trap).costed
  intro w e sig b k hb cov priv pc cur
  exact (h.idle hb cov priv pc cur).costed

end Kernel.Proofs.Direct.Assembly.Slice
