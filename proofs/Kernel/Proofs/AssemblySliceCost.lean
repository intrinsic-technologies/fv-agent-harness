import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.KeyHandoffInteriorScheduler
import Kernel.Proofs.SysTransitionPidRegistered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open KeyHandoff (GuardCheck KernelPath)
open SlotModel.SysTransition (IssuedCall PidStep PidVisit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k n : Nat} {P : Check} {V Z : Resume.Post} {S : Invariant}

def CheckedTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t a c o =>
  Tick w e sig b t a c o ∧ GuardCheck e sig t a c o

def Costed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (CheckedTick w e sig b) n k x V

theorem Costed.visit (h : Costed w e sig b V k x) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (Tick w e sig b) n k x
      (fun j y => k < j ∧ V j y) := by
  obtain ⟨n,pos,plan⟩ := h
  refine ⟨n,pos,(plan.history.map (Q := Tick w e sig b) (fun _ _ _ _ _ step => step.1)).weaken ?_⟩
  rintro j y ⟨_,lo,out⟩
  exact ⟨by omega,out⟩

def VisitRule (S : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) : Prop :=
  ∀ {t y}, CoveredPrefix e sig b t → traceWith e sig b t = y → V t y →
    (y.cpu.CPL = 3 ∧ RunControl y ∧ Stop w e sig b t y ∧ S w e sig b t y) ∨
      Costed w e sig b V t y

theorem Costed.untilUser (h : Costed w e sig b V k x) (p : Here w e sig b k x)
    (rule : VisitRule S w e sig b V) :
    Resume.PrefixPlan e sig (CheckedTick w e sig b) k x
      (fun j c => k < j ∧ c.cpu.CPL = 3 ∧ RunControl c ∧ Stop w e sig b j c ∧ S w e sig b j c) := by
  obtain ⟨n,pos,plan⟩ := h
  apply plan.history.toPrefix.bind
  rintro j c ⟨path,lo,out⟩
  obtain ⟨cov,eq,_⟩ := path.traced p.atIndex p.covered
  let inv : Resume.Post := fun t y =>
    k < t ∧ CoveredPrefix e sig b t ∧ traceWith e sig b t = y ∧ V t y
  refine Resume.PrefixPlan.loop inv ⟨by omega,cov,eq,out⟩ ?_
  rintro t y ⟨lt,covered,atY,hit⟩
  rcases rule covered atY hit with done | ⟨m,pm,more⟩
  · exact .here (.inl ⟨lt,done⟩)
  apply more.history.toPrefix.weaken
  rintro l z ⟨tail,bound,next⟩
  obtain ⟨covZ,atZ,_⟩ := tail.traced atY covered
  exact .inr ⟨by omega,by omega,covZ,atZ,next⟩

theorem Costed.paths (h : Costed w e sig b V k x) (p : Here w e sig b k x)
    (rule : VisitRule S w e sig b V) : Move S w e sig b k x ∧ KernelPath e sig k x := by
  have path := h.untilUser p rule
  constructor
  · exact Move.prefix p path (fun _ _ _ _ _ step => step.1) (fun out => out.2.2)
      p.atIndex (Nat.le_refl _) (fun _ _ hi out => Nat.not_lt_of_ge hi out.1)
  exact (path.map (Q := GuardCheck e sig) (fun _ _ _ _ _ step => step.2)).weaken
    (fun out => out.2.1)

end Kernel.Proofs.Direct.Assembly.Slice
