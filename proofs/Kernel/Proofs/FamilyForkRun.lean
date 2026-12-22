import Kernel.Proofs.FamilyForkBody
import Kernel.Proofs.FamilyForkCopyPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (SaveCheck OutsideSave)
open Direct.LoaderBoundary (PidBound)
open Direct.UserMap (LayoutWords layoutArea)
open Direct.FsRecovery (Bounded)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k : Nat}
  {s : TraceStates} {model b a : PlatformState} {p : Fin 16} {ip : Addr}

theorem ticks_restricted {l : Nat} {d : PlatformState}
    (path : Span e sig (CheckedTick w e sig model) k a l d) (mem : restricted w a.cpu.external) :
    restricted w d.cpu.external :=
  path.fold (fun _ z => restricted w z.cpu.external) mem
    fun _ _ _ _ old _ hit => old.frame (hit.1.step.frame.mono fun _ hp => .inr (.inr hp))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
