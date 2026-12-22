import Kernel.Proofs.ProcessFilesDup
import Kernel.Proofs.ProcessFilesClosePhysical

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open SlotModel.FsRun.Dup2
open SlotModel.FsRun.Fcntl (slot_nat ref_nat file counted Valid)
open SlotModel.FsRecovery.Close (Room)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {x y z : View} {i : Fin 16} {m : Ram} {d : Addr} {words : Nat}

theorem Survive.fdPut (small : d.toNat < 32) (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    Survive m (SlotModel.FsRun.Fcntl.put m i d a b) := by
  apply Survive.of_frame
  apply (put_outside small m a b).mono
  have addr := slot_nat i small
  intro q h win
  unfold Window at h win
  omega

theorem Survive.acquire (sp : x.regs[4] = 0x123ff18) (b : Body x y)
    (ok : Valid (file x.ram i x.regs[6])) :
    Survive x.ram (counted (frame (x.regs[4]-40) y) (file y.ram i y.regs[6])) := by
  have stack : SlotModel.FsRun.Fcntl.Stack x.regs[4] := by
    rw [sp]; unfold SlotModel.FsRun.Fcntl.Stack; decide
  obtain ⟨area,low⟩ := stackArea stack
  have valid : Valid (file y.ram i y.regs[6]) := by rw [file_body b]; exact ok
  have addr := ref_nat valid
  have hi := valid.2
  rw [← b.ram]
  exact (Survive.off (frame_wf area low y) (.inr (by omega))).trans
    (Survive.off (counted_wf _ valid) (.inl (by omega)))

theorem Survive.dup {tables : FdTables x.ram}
    (sp : x.regs[4] = 0x123ff18)
    (post : Dup2Post x i 0x200cae words tables z) : Survive x.ram z.ram := by
  rcases post with ⟨_,back⟩ | ⟨y,b,e,_,_,_,_,_,ram⟩ |
    ⟨y,_,small,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact Survive.of_frame (.refl _)
  · obtain ⟨_,small,ok⟩ := notEarly e
    rw [ram,emptyRam]
    exact (Survive.acquire sp b ok).trans (Survive.fdPut small _ _ _)
  obtain ⟨_,_,ok⟩ := notEarly e
  have s48 : ((x.regs[4]-40)-8).toNat = 0x123fee8 := by rw [sp]; rfl
  have st : Room ((x.regs[4]-40)-8) 40 := by unfold Room; rw [s48]; decide
  rw [ram]
  apply Survive.trans _ ((Survive.put put st).trans (Survive.fdPut small _ _ _))
  unfold callRam
  apply (Survive.acquire sp b ok).trans
  apply (Survive.fdPut small _ _ _).trans
  exact Survive.off (Linked.store_frame _ _ _ (by omega)) (.inr (by omega))

end Kernel.Proofs.Direct.ProcessFiles
