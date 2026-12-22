import Kernel.Proofs.ProcessOutsideFrames
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (AnswerStop Refused)
set_option autoImplicit false

def Stopped (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Resume.Post := fun l x =>
  AnswerStop w e sig b j i l x ∧ ∀ v, v ≠ i →
    Frame (ProcessSwitch.IssueBytes v) (traceWith e sig b j).cpu.external x.cpu.external

def DenyWithPeers : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessFiles.CheckedNumber (regRax (traceWith e sig b j).cpu).toNat →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0 →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (Stopped w e sig b j i)

def RefusedWithPeers : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (Stopped w e sig b j i)

def NumberWithPeers (num : Nat) : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = num →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (Stopped w e sig b j i)

end Kernel.Proofs.Direct.ProcessOutside
