import Kernel.Proofs.PipeRetryHistory
import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open SlotModel.Schedule (stateWord roundSlot)
open SlotModel.SysTransition (procWord IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

def NoEarlier (s : TraceStates) (i : Slot) (j d : Nat) : Prop :=
  ∀ {k p wr}, FirstUser s k → ScalarIssue s k i j p wr →
    ∀ r, j < r → r < d → ∀ ys, ¬ Commit s k r p wr ys

structure Sleeping (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Slot) (j : Nat) (ip : Addr) (d : Nat) (x : PlatformState) : Prop where
  before : j < d
  away : Away (traceWith e sig b) i j d
  saved : SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 x
  reads : nr (traceWith e sig b) j ≠ 2 →
    Frame (UserState.Reads i) (traceWith e sig b j).cpu.external x.cpu.external
  quiet : NoEarlier (Execution.traceWith e sig b) i j d

def BlockedIO (x : PlatformState) (i : Slot) : Prop :=
  stateWord x.cpu.external i = 2 ∧ (procWord i x.cpu.external 14).toNat < 4

def Sleepers (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (d : Nat) (x : PlatformState) : Prop :=
  ∀ i, BlockedIO x i → ∃ j ip, Sleeping w e sig b i j ip d x

structure Carried (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Slot) (k : Nat) (x : PlatformState) (l : Nat) (y : PlatformState) :
    Prop where
  prior : BlockedIO x i
  le : k ≤ l
  away : ∀ r, k ≤ r → r < l → ¬ User (traceWith e sig b) r i
  words : Frame (IssueBytes i) x.cpu.external y.cpu.external
  reads : procWord i x.cpu.external 14 ≠ 2 →
    Frame (UserState.Reads i) x.cpu.external y.cpu.external
  quiet : ∀ {j ip}, Sleeping w e sig b i j ip k x →
    ∀ {a p wr}, FirstUser (Execution.traceWith e sig b) a →
      ScalarIssue (Execution.traceWith e sig b) a i j p wr →
      ∀ r, k ≤ r → r < l → ∀ ys, ¬ Commit (Execution.traceWith e sig b) a r p wr ys

def NewOrCarried (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (v : Slot) (j l : Nat) (y : PlatformState) : Prop :=
  ∀ i, BlockedIO y i →
    (i = v ∧ ∃ ip, Sleeping w e sig b i j ip l y) ∨
    Carried w e sig b i j (traceWith e sig b j) l y

def Observation (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (d : Nat) : Prop :=
  CoveredPrefix e sig b d ∧ (∃ i, BlockedIO (traceWith e sig b d) i) ∧
    ((traceWith e sig b d).cpu.CPL = 3 ∨
      ∃ u ret idle first n flag,
        ParkEntry w e sig b u ret idle first n flag d (traceWith e sig b d))

end Kernel.Proofs.Direct.PipeRetry
