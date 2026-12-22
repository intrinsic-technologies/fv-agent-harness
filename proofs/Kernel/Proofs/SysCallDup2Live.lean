import Kernel.Proofs.ColdGuardSlotFcntlCopy
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat counted)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r : Ram} {n : BitVec 16}

theorem refs_load (m : Ram) (j : Fin 128) :
    (openFile m j).refs = (memLoad m (fileField j.val 0) 32).toNat := by
  rw [Linked.openFile_eq]

theorem refs_bound (bal : Balanced m) (j : Fin 128) : (openFile m j).refs ≤ 512 := by
  rw [FsRecovery.file_refs]
  exact bal.bound j

theorem live_of_slot (bal : Balanced m) (i : Fin 16) (fd : Fin 32) (j : Fin 128)
    (slot : (ramReadU16 m (fdAddr KernelLinkMap.pinned i fd)).toNat = j.val+1) :
    (openFile m j).refs ≠ 0 := by
  rw [FsRecovery.file_refs]
  intro h
  exact bal.holds i fd j slot (UInt32.toNat_inj.mp h)

theorem refs_frame (j : Fin 128)
    (fr : Frame (Window (0x211d60 + 24*j.val) 4) m r) : (openFile r j).refs = (openFile m j).refs := by
  have hj := j.isLt
  have a := fileField_toNat (i := j.val) (off := 0) (by omega)
  rw [refs_load,refs_load,fr.load ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩]

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
