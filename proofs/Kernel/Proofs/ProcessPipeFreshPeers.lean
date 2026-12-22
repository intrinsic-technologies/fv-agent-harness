import Kernel.Proofs.ProcessPipeFresh
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (ParkedCaller AnswerReady)
open ProcessSwitch (Waiting)
open Assembly.Slice (UserResources)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192

def FreshPeers (s : TraceStates) (i : Slot) (j : Nat) (a : PlatformState) : Prop :=
  ∀ v, v ≠ i → Frame (ProcessSwitch.IssueBytes v) (s j).cpu.external a.cpu.external ∧
    Frame (UserState.Reads v) (s j).cpu.external a.cpu.external ∧
    Frame (FxState.Save.region v) (s j).cpu.external a.cpu.external ∧
    SlotModel.Schedule.owner a.cpu.external ≠ SlotModel.SysTransition.slotWord (some v)

def StrongFreshSchedule (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k j : Nat) (i : Slot) (ip : Addr) (p : Rings.Pipe) (wr : Bool) (l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ u r m a, u < r ∧ r < m ∧ m ≤ l ∧ FreshSpan s k i j u r m p wr ∧
    FreshPeers s i j a ∧
    (((s r).cpu.GPR[0] = kBlock ∧ FreshPark w e sig b j i ip m a ∧
       ∀ t, u ≤ t → t < r → ∀ xs, ¬ Commit s k t p wr xs) ∨
     ((s r).cpu.GPR[0] ≠ kBlock ∧
       AnswerReady w e sig b (UserResources w) i (s r).cpu.GPR[0] m a ∧
       Waiting w e sig b j i ip (s r).cpu.GPR[0] 1 r a ∧
       (Next s i j l → AttemptReturn s i r l → AttemptResult s k i j u r l p wr)))

def StrongFreshScalar : Prop :=
  ∀ {w e sig b k j i n ip p wr l},
    PhysicalEntry LiveQueueVisits w e sig b j i → IssuedCall w e sig b j i n ip →
    FirstUser (traceWith e sig b) k → CoveredPrefix e sig b l → j < l →
    ScalarIssue (traceWith e sig b) k i j p wr →
    let s := traceWith e sig b
    StrongFreshSchedule w e sig b k j i ip p wr l ∨
      ((s l).cpu.CPL ≠ 3 ∧ AttemptPrefix s k i j j l p wr ∧
        ∀ t, j ≤ t → t < l → ∀ q v xs, Commit s k t q v xs → q = p)

theorem StrongFreshScalar.forget (h : StrongFreshScalar) : FreshScalar := by
  intro w e sig b k j i n ip p wr l entry call first cov lt issue
  rcases h entry call first cov lt issue with ⟨u,r,m,a,ur,rm,ml,span,_,out⟩ | pending
  · exact .inl ⟨u,r,m,a,ur,rm,ml,span,out⟩
  exact .inr pending

end Kernel.Proofs.Direct.ProcessPipeCall
