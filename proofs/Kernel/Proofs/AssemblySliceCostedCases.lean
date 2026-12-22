import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.AssemblySliceRules
import Kernel.Proofs.BootContinuationRecurrence
import Kernel.Proofs.ConsoleRunAfterVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt VisitCases)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure CostedCases (poll : Invariant) : Prop where
  decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  syscall : ∀ {w e sig b k i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k (traceWith e sig b k) i →
    UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → ¬ FreshGetpid i (traceWith e sig b k) →
    Costed w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) (traceWith e sig b (k+1))
  fault : ∀ {w e sig b k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y →
    Costed w e sig b (VisitAt w e sig b (poll w e sig b)) (k+1) y
  idle : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b k →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    poll w e sig b k (traceWith e sig b k) →
    Costed w e sig b (VisitAt w e sig b (poll w e sig b)) k (traceWith e sig b k)

variable {poll : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

theorem CostedCases.rule (h : CostedCases poll) (hb : Booted pin w e b) :
    VisitRule Recurring w e sig b (VisitAt w e sig b (poll w e sig b)) := by
  rintro k x cov eq (⟨here,i,src⟩ | ⟨priv,pc,cur⟩)
  · exact .inl ⟨src.user.cpu.ready.slot.user.cpl,⟨here.intact.text,here.intact.masked⟩,
      .user src.user,(Later.user src).route⟩
  subst x
  exact .inr (h.idle hb cov priv pc cur)

theorem CostedCases.remaining (h : CostedCases poll) : RemainingCases := by
  refine ⟨h.decode,?_,?_⟩
  · intro w e sig b k i n ip p src log call other
    exact (h.syscall p src log call other).paths p (h.rule p.boot)
  intro w e sig b k x i y o p src eq tr log trap
  exact (h.fault p src eq tr log trap).paths p (h.rule p.boot)

theorem CostedCases.visits (h : CostedCases poll) (hb : Booted pin w e b) :
    VisitCases w e sig b (poll w e sig b) := by
  refine ⟨h.decode,?_,?_,?_⟩
  · intro k i n ip p src log call other
    obtain ⟨_,_,plan⟩ := (h.syscall p src log call other).visit
    exact plan.plan.weaken fun out => out.2
  · intro k x i y o p src eq tr log trap
    obtain ⟨_,_,plan⟩ := (h.fault p src eq tr log trap).visit
    exact plan.plan.weaken fun out => out.2
  intro k cov priv pc cur
  obtain ⟨_,_,plan⟩ := (h.idle hb cov priv pc cur).visit
  exact plan.plan

theorem CostedCases.progress (h : CostedCases poll) : Kernel.Proofs.Checked.FiniteNmiProgress pin :=
  BootPair.progressOfCases fun hb _ _ => ⟨_,h.visits hb⟩

theorem CostedCases.targets (h : CostedCases poll) (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation)
    (paired : RunIngress.Local Assembly.ExecutionInvariant Assembly.IngressCondition) (mac : Kernel.Proofs.Checked.selectedMacAdoption) :
    Kernel.Proofs.Checked.Results :=
  h.remaining.targets net h.progress paired mac (Console.ruleOfCases h.remaining.cases)

end Kernel.Proofs.Direct.Assembly.Slice
