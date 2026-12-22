import Kernel.Proofs.ProcessFileRegularLiveRow
import Kernel.Proofs.ProcessFilesDomainRmdir
import Kernel.Proofs.ProcessFilesDomainChdir
import Kernel.Proofs.ProcessFilesRenameTables

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (chdirStoreRam chdirIncRam chdirClearRam)
open SlotModel.FsRun.Paths (chdirStoreKeep_frame ChdirStoreKeep)
open SlotModel.FsRun.Paths.Remove (Change Untouched putRam)
open SlotModel.FsRun.Paths.Remove (detached)
open SlotModel.FsRun.Rename.Trace (Payload)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private theorem directoryFiles {m n : Ram} {j : Nat} {s : Addr} (hi : j < 256)
    (room : SlotModel.FsRun.Paths.Remove.Room s) (change : Change j s m n) :
    Frame (Window 0x211d60 0xc00) m n := by
  refine change.frame.mono ?_
  intro p hp
  have := inodeAddr_bounds hi
  unfold SlotModel.FsRun.Paths.Remove.Room at room
  unfold Untouched Window
  unfold Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem rmdirHandler (occ : AtUser Occupied) (answer : AfterAnswer LiveTables) :
    Handler (fun nr => nr = 13) := by
  apply handlerOfLive (select := fun nr => nr = 13) occ
  refine rmdirAccount (P := LiveTables) LiveTables.framed LiveTables.replyFrame ?_ answer
  intro m n j bp lo hi old effect eq
  have room : SlotModel.FsRun.Paths.Remove.Room 0x123fef8 := ⟨by decide,by decide⟩
  have path : Change j 0x123fef8 m n :=
    ((Change.detach m lo hi room).trans (Change.call _ j room 0x2048e1)).trans
      (Change.put lo hi room effect)
  have link : Payload m (detached m j) :=
    Payload.store (0#64) hi (fieldAddr_toNat hi (c := 24) (by decide)) (by decide) (by decide)
  have saved : Survive (detached m j) (putRam m j) :=
    Survive.off (store_frame _ 0x123fef8 0x2048e1#64 (by decide)) (.inr (by decide))
  exact old.renamed
    (link.trans (.ofSurvive (saved.trans (Survive.release effect hi room.stack eq))))
    (directoryFiles hi room path)

theorem chdirHandler (occ : AtUser Occupied) (answer : AfterAnswer LiveTables) :
    Handler (fun nr => nr = 16) := by
  apply handlerOfLive (select := fun nr => nr = 16) occ
  refine chdirRow (P := LiveTables) (fun fr old => old.frame fr) ?_ ?_ answer
  · intro m slot n o hn ho old
    have field := field_nat slot (off := 724) (by decide)
    have newRef : Payload m (memStore m (inodeAddr n + 32) (inoRefs m n + 1)) :=
      Payload.store (inoRefs m n + 1) hn (fieldAddr_toNat hn (c := 32) (by decide))
        (by decide) (by decide)
    have dir : Survive (memStore m (inodeAddr n + 32) (inoRefs m n + 1))
        (chdirIncRam m slot n) :=
      Survive.off (store_frame _ (fieldAddr slot 724) (BitVec.ofNat 32 n)
        (by omega)) (.inl (by omega))
    have oldRef : Payload (chdirIncRam m slot n) (chdirStoreRam m slot n o) :=
      Payload.store (inoRefs (chdirIncRam m slot n) o - 1) ho
        (fieldAddr_toNat ho (c := 32) (by decide)) (by decide) (by decide)
    refine old.renamed ((newRef.trans (.ofSurvive dir)).trans oldRef)
      ((chdirStoreKeep_frame m slot hn ho).mono ?_)
    intro p hp
    have := inodeAddr_bounds hn
    have := inodeAddr_bounds ho
    unfold ChdirStoreKeep Window
    unfold Window at hp
    omega
  intro m o lo hi fs old
  have change := SlotModel.FsRun.Paths.chdirFreeChange lo hi fs
  have room : SlotModel.FsRun.Paths.Remove.Room 0x123ff00 := ⟨by decide,by decide⟩
  refine old.renamed ?_ (directoryFiles hi room change)
  intro j hj live c bits fit
  by_cases same : o = j
  · subst j
    exact absurd (clearGeneration hi (SlotModel.FsRecovery.Inode.walk m o 2048)) live
  have untouched : Frame (Window (inodeAddr j).toNat 8296) m
      (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o) := by
    refine change.frame.mono ?_
    intro p hp
    have := inodeAddr_bounds hj
    have := inodeAddr_apart hi hj same
    unfold Untouched Window
    unfold Window at hp
    simp only [BitVec.reduceToNat]
    omega
  exact Fields.of_slot hj untouched c bits (by omega)

end Kernel.Proofs.Direct.ProcessFiles.Regular
