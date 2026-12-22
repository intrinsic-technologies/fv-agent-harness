import Kernel.Proofs.ProcessFileBytesPathSpec
import Kernel.Proofs.ProcessFileBytesResult
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false

def Peers (s : TraceStates) (j : Nat) (i : Slot) (x : PlatformState) : Prop :=
  ∀ v, v ≠ i → Frame (ProcessSwitch.IssueBytes v) (s j).cpu.external x.cpu.external

def Stopped (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Slot) : Resume.Post := fun l x =>
  AnswerStop w e sig b j i l x ∧ Peers (traceWith e sig b) j i x

def ResumeAnswer : Prop :=
  ∀ {w e sig b i v l x j}, PhysicalEntry LiveQueueVisits w e sig b i v →
    Stopped w e sig b i v l x → traceWith e sig b l = x →
    CoveredPrefix e sig b j → i < l → l ≤ j → Adjacent (traceWith e sig b) i j →
    Backward (traceWith e sig b) l j

def DenyWithPeers : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessFiles.CheckedNumber (nr (traceWith e sig b) j) →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0 →
    Resume.PrefixPlan e sig ProcessFilePool.Tick (j+1) (traceWith e sig b (j+1))
      (Stopped w e sig b j i)

def NumberWithPeers (num : Nat) : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → nr (traceWith e sig b) j = num →
    Resume.PrefixPlan e sig ProcessFilePool.Tick (j+1) (traceWith e sig b (j+1))
      (Stopped w e sig b j i)

end Kernel.Proofs.Direct.ProcessFileBytes
