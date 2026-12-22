import Kernel.Proofs.RoleLoaderExecInodeSeg
import Kernel.Proofs.ProcRecoveryLoadRows
import Kernel.Proofs.ProcRecoveryLoadPublic

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
slot_rule ProcRecovery.Load.finish
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s src info : Addr} {n j k nr : Nat}
  {x y z x0 : View} {w : InitialWorld} {D : Addr → Prop} {a m t : Ram}

theorem one_frameI (fr : Frame ProcRecovery.scratch m t) (hi : j < 16) (i : Fin 16) (a : Ram) :
    oneCostI i x0 n t j a = oneCostI i x0 n m j a := by
  obtain ⟨ty,off,va,file,len⟩ := row_frame fr j hi
  unfold oneCostI segmentCostI pageCount afterMapCostI segmentCopyCostI firstPage Check.endVal
  rw [ty,off,va,file,len]

end Kernel.Proofs.Direct.ProcRecovery.Load
