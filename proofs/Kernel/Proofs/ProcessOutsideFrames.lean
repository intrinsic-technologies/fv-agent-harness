import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (AnswerStop Refused)
set_option autoImplicit false

def KeptTick (P : Addr → Prop) : Check := fun _ x y _ =>
  x.cpu.CPL = 0 ∧ Frame P x.cpu.external y.cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external

abbrev FileTick := KeptTick FsRun.TableBytes
abbrev InodeTick := KeptTick FsRun.Metadata

def DenyPlan : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → ProcessFiles.CheckedNumber (regRax (traceWith e sig b j).cpu).toNat →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0 →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j i)

def RefusedPlan : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j i)

def PidPlan : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 31 →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j i)

def SeekPlan : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 6 →
    Resume.PrefixPlan e sig InodeTick (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j i)

def ArrivalPlan : Prop :=
  ∀ {w e sig b j i n ip num}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = num →
    num < 34 → Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (ProcessFiles.Arrived w e sig b j i ip num)

def SeekFilePlan : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 6 →
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j i)

end Kernel.Proofs.Direct.ProcessOutside
