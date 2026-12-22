import Kernel.Proofs.ProcessOutExecBody
import Kernel.Proofs.RunGuardPhysicalCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Direct.UserMap (cr3Addr)
open SlotModel.FaultDispatch (ExitStack Cleaned cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192

def Cleanup : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {s i : Fin 16} {a : Addr} {b : PlatformState},
    EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200fbd → b.cpu.GPR[4] = a → ExitStack a →
    b.cpu.GPR[3] = entryAddr i → b.cpu.GPR[15] = bump i.val →
    Paging.LayoutWords b.cpu.external →
    ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32 →
    (s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) →
    Resume.PlanCost e sig (WithInodes (CleanupEvent w e sig)) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c)

end Kernel.Proofs.Direct.ProcessOutside.Exec
