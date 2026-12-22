import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.RunGuardFreshBlocked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Replied)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def WakeFrame (P : Ram → Prop) : Prop :=
  ∀ {i m n}, Frame (SlotModel.Schedule.WakeOutside i) m n → P m → P n

def AfterPark (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i m x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    RunGuardCold.ParkedCaller w e sig b i m x →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < m → m ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

def BlockedRow (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i n ip l t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → CoveredPrefix e sig b l →
    NextUser (traceWith e sig b) j l → t ≤ l →
    Replied w e sig b j i ip t (traceWith e sig b t) →
    Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu) →
    (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock →
    j+1+1 ≤ t → P (traceWith e sig b t).cpu.external → P (traceWith e sig b l).cpu.external

end Kernel.Proofs.Direct.ProcessFiles.Regular
