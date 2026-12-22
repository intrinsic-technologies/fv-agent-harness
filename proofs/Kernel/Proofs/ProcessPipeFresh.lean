import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.ProcessSwitchBoundary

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

structure FreshSpan (s : TraceStates) (k : Nat) (i : Slot) (j u r m : Nat)
    (p : Rings.Pipe) (wr : Bool) : Prop where
  entry : AttemptEntry s i j u p
  prefixOfCall : AttemptPrefix s k i j u r p wr
  only : ∀ t, j ≤ t → t < m → ∀ q v xs, Commit s k t q v xs → q = p ∧ u ≤ t ∧ t < r

def FreshPark (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Slot) (ip : Addr) (m : Nat) (a : PlatformState) : Prop :=
  let s := traceWith e sig b
  ParkedCaller w e sig b i m a ∧
  Waiting w e sig b j i ip (regRax (s j).cpu) 2 j a ∧
  ∀ q v, Endpoint s i j q v ↔
    selected a.cpu.external i (s j).cpu.GPR[7] q v ∧ Transport.bootPipe link s m q.val

def FreshSchedule (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k j : Nat) (i : Slot) (ip : Addr) (p : Rings.Pipe) (wr : Bool) (l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ u r m a, u < r ∧ r < m ∧ m ≤ l ∧ FreshSpan s k i j u r m p wr ∧
    (((s r).cpu.GPR[0] = kBlock ∧ FreshPark w e sig b j i ip m a ∧
       ∀ t, u ≤ t → t < r → ∀ xs, ¬ Commit s k t p wr xs) ∨
     ((s r).cpu.GPR[0] ≠ kBlock ∧
       AnswerReady w e sig b (UserResources w) i (s r).cpu.GPR[0] m a ∧
       Waiting w e sig b j i ip (s r).cpu.GPR[0] 1 r a ∧
       (Next s i j l → AttemptReturn s i r l → AttemptResult s k i j u r l p wr)))

def FreshScalar : Prop :=
  ∀ {w e sig b k j i n ip p wr l},
    PhysicalEntry LiveQueueVisits w e sig b j i → IssuedCall w e sig b j i n ip →
    FirstUser (traceWith e sig b) k → CoveredPrefix e sig b l → j < l →
    ScalarIssue (traceWith e sig b) k i j p wr →
    let s := traceWith e sig b
    FreshSchedule w e sig b k j i ip p wr l ∨
      ((s l).cpu.CPL ≠ 3 ∧ AttemptPrefix s k i j j l p wr ∧
        ∀ t, j ≤ t → t < l → ∀ q v xs, Commit s k t q v xs → q = p)

end Kernel.Proofs.Direct.ProcessPipeCall
