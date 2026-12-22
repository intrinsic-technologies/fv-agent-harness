import Kernel.Proofs.FamilyPathsRemoveResolved
import Kernel.Proofs.WordCompareOpenRollback
import Kernel.Proofs.RunGuardPhysicalReleaseJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.Direct.FsRun.Paths (DirectoryBytes directoryTables)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback (unlinked links)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def detached (m : Ram) (j : Nat) := memStore m (inodeAddr j + 24) (0#64)

variable {m n t : Ram} {j : Nat} {s bp : Addr} {rs : Regs}

def Room (s : Addr) : Prop := 0x1220008 ≤ s.toNat ∧ s.toNat + 8 ≤ 0x123ff18

theorem Room.stack (h : Room s) : Direct.FsRecovery.Inode.Stack s :=
  ⟨h.1,Nat.le_trans h.2 (by decide)⟩

def Untouched (j : Nat) (s : Addr) (p : Addr) : Prop :=
  ¬ Window (inodeAddr j).toNat 8296 p ∧ ¬ Window 0x429300 0x200000 p ∧
    ¬ Window (s.toNat - 8) 16 p

structure Change (j : Nat) (s : Addr) (m n : Ram) : Prop where
  frame : Frame (Untouched j s) m n
  effect : PathEffect m n

theorem Change.trans (a : Change j s m n) (b : Change j s n t) : Change j s m t :=
  ⟨a.frame.trans b.frame,a.effect.trans b.effect⟩

theorem Change.ofFrame (lo : 4 ≤ j) (hi : j < 256) (room : Room s)
    (fr : Frame (Untouched j s) m n)
    (valid : ∀ {w : InitialWorld}, RuntimeTables w m → RamfsInv poolWords n ∧ Direct.FsRun.Protected w n) :
    Change j s m n := by
  have bounds := inodeAddr_bounds hi
  have addr := inodeAddr_toNat hi
  unfold Room at room
  have dir : Frame DirectoryBytes m n := by
    refine fr.mono ?_
    intro p hp
    unfold DirectoryBytes Window at hp
    unfold Untouched Window
    omega
  refine ⟨fr,fr.mono ?_,dir.mono ?_,?_⟩
  · intro p hp
    have keep := hp.2
    unfold BodyKeep BootPT.area at keep
    unfold Untouched Window
    omega
  · intro p hp
    have := Registry.file_bounds hp
    exact .inl ⟨by omega,by omega⟩
  · intro w old
    obtain ⟨inv,key⟩ := valid old
    exact (directoryTables old dir inv key).1

theorem Change.clearLink (m : Ram) (lo : 4 ≤ j) (hi : j < 256) (room : Room s) :
    Change j s m (unlinked m j) := by
  have bounds := inodeAddr_bounds hi
  have atLink := links hi
  refine ofFrame lo hi room ?_ ?_
  · unfold unlinked
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    unfold Untouched Window at hp
    omega
  · intro w old
    exact ⟨old.boot.fs.store_hdr hi 0#32 atLink (by decide) (by decide),
      old.boot.key.store_hdr hi 0#32 atLink (by decide) (.inl (by omega))⟩

theorem Change.detach (m : Ram) (lo : 4 ≤ j) (hi : j < 256) (room : Room s) :
    Change j s m (detached m j) := by
  have bounds := inodeAddr_bounds hi
  have atParent : (inodeAddr j + 24).toNat = (inodeAddr j).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  refine ofFrame lo hi room ?_ ?_
  · unfold detached
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    unfold Untouched Window at hp
    omega
  · intro w old
    exact ⟨old.boot.fs.store_detach hi,
      old.boot.key.store_hdr hi 0#64 atParent (by decide) (.inl (by omega))⟩

theorem Change.call (m : Ram) (j : Nat) (room : Room s) (ret : Addr) :
    Change j s m (memStore m s ret) := by
  unfold Room at room
  constructor
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    unfold Untouched Window at hp
    omega
  · apply PathEffect.scratch
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    apply hp.2
    exact .inl ⟨by omega,by omega⟩

theorem releaseFrame (wr : RamWriteFrame m n [⟨(inodeAddr j).toNat,8296⟩,blkBitmapRegion])
    (s : Addr) : Frame (Untouched j s) m n := by
  intro p hp
  apply wr.outside
  simp only [outside_cons,outside_nil,blkBitmapRegion]
  unfold Untouched Window at hp
  omega

theorem Change.put (lo : 4 ≤ j) (hi : j < 256) (room : Room s)
    (e : Direct.FsRecovery.Inode.Effects poolWords j m s bp n) : Change j s m n := by
  refine ofFrame lo hi room (Frame.trans ?_ (releaseFrame e.writes s)) ?_
  · have prev := room.stack.prev
    unfold Room at room
    unfold Direct.FsRecovery.Inode.saved
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    unfold Untouched Window at hp
    omega
  · exact fun old => ⟨e.inv,e.secret _ _ old.boot.key⟩

theorem Change.free (lo : 4 ≤ j) (hi : j < 256) (room : Room s)
    (freed : Freed poolWords j 2048 m n) : Change j s m (clearSlot n j) :=
  ofFrame lo hi room (releaseFrame (freed.clear_frame hi) s)
    fun old => ⟨freed.clear_inv hi,freed.clear_secret hi (by omega) old.boot.key⟩

theorem Change.exit (h : Change j 0x123fef8 m n) (hi : j < 256)
    (saved : Exit rs m) : Exit rs n := by
  have := inodeAddr_bounds hi
  apply saved.frame
  refine h.frame.mono ?_
  intro p hp
  unfold Window at hp
  unfold Untouched Window
  simp only [BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
