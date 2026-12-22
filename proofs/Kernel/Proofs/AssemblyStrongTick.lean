import Kernel.Proofs.FlowCertAssemblyRestCases
import Kernel.Proofs.HighCopyIngressAfterReload
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def StrongTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  CheckedRest w e sig b k x y o ∧ RunIngress.PairedAll w e sig b k x y o

def StrongCosted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (StrongTick w e sig b) n k x V

structure StrongCases (poll : Invariant) : Prop where
  decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  syscall : ∀ {w e sig b k i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k (traceWith e sig b k) i →
    UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → ¬ FreshGetpid i (traceWith e sig b k) →
    StrongCosted w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) (traceWith e sig b (k+1))
  fault : ∀ {w e sig b k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y →
    StrongCosted w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) y
  idle : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b k →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    poll w e sig b k (traceWith e sig b k) →
    StrongCosted w e sig b (VisitAt w e sig b (poll w e sig b)) k (traceWith e sig b k)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n : Nat} {o : StepObs} {P : Check} {V Z : Resume.Post}

theorem StrongCosted.ofPlan (plan : Resume.PlanCost e sig P n k x Z) (pos : 0 < n)
    (check : ∀ t a c obs, Edge e sig t a c obs → P t a c obs → StrongTick w e sig b t a c obs)
    (finish : ∀ {j c}, Span e sig P k x j c → k+n ≤ j → Z j c → V j c) :
    StrongCosted w e sig b V k x := by
  refine ⟨n,pos,(plan.history.map check).weaken ?_⟩
  rintro j c ⟨path,lo,out⟩
  exact finish path lo out

theorem strongAfter (head : Resume.PlanCost e sig (StrongTick w e sig b) n k x Z)
    (positive : 0 < n)
    (next : ∀ {l y}, Z l y → StrongCosted w e sig b V l y) : StrongCosted w e sig b V k x := by
  have tail : ∀ {l y}, Z l y → ∃ m, Resume.PlanCost e sig (StrongTick w e sig b) m l y V := by
    intro l y out
    obtain ⟨m,_,plan⟩ := next out
    exact ⟨m,plan⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable head tail
  exact ⟨n+m,by omega,plan⟩

end Kernel.Proofs.Direct.Assembly.Slice
