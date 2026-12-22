import Kernel.Proofs.FamilyExecPreSource
import Kernel.Proofs.FamilyExecPreHandoff
import Kernel.Proofs.RoleLoaderExecInodeSource
import Kernel.Proofs.DwordCompareWriteResources

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {rs : Direct.ProcessRun.Regs} {m r : Ram} {z : View} {n : Nat}

theorem AtValidate.inodeSource (h : AtValidate rs m n z) (bound : n < 256) :
    InodeSource z.ram n := by
  refine ⟨bound,h.kind,h.inode,h.off,?_⟩
  rw [h.data,BitVec.add_comm (0x222ae8 : Addr),size_addr n]
  have := inodeAddr_bounds bound
  have off : (inodeAddr n + 8).toNat = (inodeAddr n).toNat + 8 :=
    fieldAddr_toNat bound (c := 8) (by decide)
  refine (h.frame.load ⟨by omega,by omega,?_⟩).symm
  intro p lo hi
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
