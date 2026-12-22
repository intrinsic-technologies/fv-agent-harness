import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessPathSemantics
import Kernel.Proofs.FamilyPathsMkdirTests

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths (pathScratch)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def ArrivedSource : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a : PlatformState} {i : Fin 16} {j n num l t va : Nat} {ip : Addr},
    PhysicalEntry LiveQueueVisits w e sig b j i → IssuedCall w e sig b j i n ip →
    Arrived w e sig b j i ip num l h → Span e sig (SlotModel.KernelChecked w e sig) l h t a →
    Frame (fun p => Inputs p ∧ ¬ pathScratch p) h.cpu.external a.cpu.external →
    ProcessPath.Source (traceWith e sig b j) a i va

end Kernel.Proofs.Direct.ProcessFiles
