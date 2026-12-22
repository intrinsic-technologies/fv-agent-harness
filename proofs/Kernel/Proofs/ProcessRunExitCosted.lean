import Kernel.Proofs.ProcessRunExitReturn
import Kernel.Proofs.ProcessRunExitScan
import Kernel.Proofs.AssemblySliceCostCleanup
import Kernel.Proofs.RunGuardCost

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.ProcessExit.exit_return
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick LaterUser)
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open SlotModel.ProcessRun (OrphanEntry exitStatus)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.SysTransition (IssuedCall AtSchedule)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d z : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

theorem windowInside {a : Addr} (lo : 0x123ff08 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Inside (Window ((0x123fee0 : Addr).toNat + 40) (0x1240000 - ((0x123fee0 : Addr).toNat + 40))) a 8 := by
  unfold Inside Window
  simp only [BitVec.reduceToNat]
  exact ⟨by omega,by omega,fun _ l h => ⟨by omega,by omega⟩⟩

theorem exitLit : (0x123fee0 : Addr) + 48 = 0x123ff10 := by decide

end Kernel.Proofs.Direct.SlotModel.ProcessExit
