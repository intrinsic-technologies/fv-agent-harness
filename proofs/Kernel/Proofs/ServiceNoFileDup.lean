import Kernel.Proofs.ServiceNoFileRetain
import Kernel.Proofs.SysCallDup2Exit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open Kernel.Proofs.Direct.ServiceNoFile (Safe)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Dup2Exit.service {w : InitialWorld} {i : Fin 16} {x z : View}
    {tables : FdTables x.ram} (ex : Dup2Exit w i x tables z) (h : Safe x.ram) :
    Safe z.ram := by
  rcases ex.chan with keep | ⟨d,f,keep,copy⟩
  · exact h.retains ex.runtime keep
  apply h.survivors ex.runtime keep.files
  intro p g nz
  by_cases hit : (p,g) = (i,d)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
    exact ⟨f,congrArg UInt16.toNat copy.number⟩
  exact ⟨g,congrArg UInt16.toNat (keep.slot p g hit nz).1⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
