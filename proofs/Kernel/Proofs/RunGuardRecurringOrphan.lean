import Kernel.Proofs.AssemblySliceCostCleanup
import Kernel.Proofs.UserFaultOrphan
import Kernel.Proofs.RunGuardRecurringTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel
open SlotModel.ProcessRun (releaseCost)
open SlotModel.FaultDispatch (Resources AtOrphan CleanupStep cleanupCost)
open UserFault (Hardware)
open UserMap (cr3Addr)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

theorem exitResources (src : LaterUser w e sig b k x i)
    (layout : UserMap.LayoutWords x.cpu.external)
    (root : WordAt x.cpu.external 0x20d010 0x1a00000)
    (cwd : (memLoad x.cpu.external (Direct.ProcessRun.fieldAddr i 724) 32).toNat < 256)
    (ramfs : KernelObjects.Ramfs.RamfsInv FsRun.poolWords x.cpu.external) :
    Resources i x.cpu.external :=
  ⟨layout,⟨root,layout.slot⟩,cwd,src.user.system.files,src.user.system.balanced,
    src.user.system.ends,ramfs⟩

end Kernel.Proofs.Direct.RunGuardCold
