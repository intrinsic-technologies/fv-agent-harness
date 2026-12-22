import Kernel.Proofs.ProcessFileRegularResult
import Kernel.Proofs.ProcessFilesScalarReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Replied)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def DenialRow (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    CheckedNumber (regRax (traceWith e sig b j).cpu).toNat →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0 →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l →
    P (traceWith e sig b j).cpu.external → P (traceWith e sig b l).cpu.external

def ScalarRow (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i n ip l t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → CoveredPrefix e sig b l →
    NextUser (traceWith e sig b) j l → t ≤ l →
    Replied w e sig b j i ip t (traceWith e sig b t) →
    (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock →
    j+1+1 ≤ t → P (traceWith e sig b t).cpu.external → P (traceWith e sig b l).cpu.external

end Kernel.Proofs.Direct.ProcessFiles.Regular
