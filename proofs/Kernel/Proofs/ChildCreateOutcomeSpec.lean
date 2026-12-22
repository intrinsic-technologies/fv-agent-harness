import Kernel.Proofs.ChildCreateReplySpec

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold.Fresh (RepliedW)

def Outcome (x y : PlatformState) : Prop :=
  (y.cpu.GPR[0].toInt < 0 ∧ Frame FsRun.TableBytes x.cpu.external y.cpu.external) ∨
    ∃ row, Allocation x y row

def PipeOutcome : Prop :=
  ∀ {w e sig b j n ip l}, PhysicalEntry LiveQueueVisits w e sig b j 1 →
    IssuedCall w e sig b j 1 n ip →
    let s := traceWith e sig b
    (s j).cpu.GPR[0].toNat = 27 → (s j).cpu.GPR[6].toNat = 0 →
    Available (s j).cpu.external → j < l → (s l).cpu.CPL = 3 →
    ∃ t, j + 2 ≤ t ∧ t ≤ l ∧ CoveredPrefix e sig b t ∧
      RepliedW w e sig b j 1 ip t (s t) ∧
      (s t).cpu.GPR[0] ≠ KernelObjects.Dispatch.kBlock ∧ Outcome (s j) (s t)

def FailedPipe : Prop :=
  ∀ {w e sig b j l}, Booted pin w e b → CoveredPrefix e sig b l →
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Call pin s 1 j → ProcessView.Next s 1 j l →
    (s j).cpu.GPR[0].toNat = 27 → (s j).cpu.GPR[6].toNat = 0 →
    Available (s j).cpu.external → (s l).cpu.GPR[0].toInt < 0 →
    Available (s l).cpu.external

end Kernel.Proofs.Direct.ChildCreate
