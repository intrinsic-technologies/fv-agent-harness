import Kernel.Proofs.FsRunDirectory
import Kernel.Proofs.RoleLoaderHandoff
import Kernel.Proofs.RegistryBootFd
import Kernel.Proofs.RegistryFileTables

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.SymbolRegions Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {m n : Ram} {x y : View}

def Metadata (a : Addr) : Prop :=
  Window 0x20d000 8 a ∨ (0x222ae0 ≤ a.toNat ∧ a.toNat < 0x629300)

theorem metadata_agreement (fr : Frame Metadata m n) : AgreeOn ramfsInvSupport m n := by
  have bounds : ∀ r ∈ ramfsInvSupport, 0x222ae0 ≤ r.start ∧ r.start + r.size ≤ 0x629300 :=
    by decide +kernel
  intro r hr j hj
  have := bounds r hr
  symm
  apply fr
  right
  rw [addr_nat (by omega)]
  omega

theorem protected_after_files (old : Protected w m) (agree : AgreeOn ramfsInvSupport m n)
    (files : ∀ j, j < 128 → ¬ (ofKind n j = 1 ∧ ofObj n j = 2)) :
    Protected w n := by
  have h := MetaAgree.of_agreeOn agree (by simp [ramfsInvSupport])
  refine {
    key_blocks := old.key_blocks
    root_uid := (h.uid (i := 0) (by decide)).symm.trans old.root_uid
    root_mode := (h.mode (i := 0) (by decide)).symm.trans old.root_mode
    dir_id := (h.id (i := 1) (by decide)).symm.trans old.dir_id
    dir_uid := (h.uid (i := 1) (by decide)).symm.trans old.dir_uid
    dir_mode := (h.mode (i := 1) (by decide)).symm.trans old.dir_mode
    dir_parent := (h.parent (i := 1) (by decide)).symm.trans old.dir_parent
    dir_nlink := (h.nlink (i := 1) (by decide)).symm.trans old.dir_nlink
    dir_name := (h.ino 1 (by decide) 40 56 (by decide)).symm.trans old.dir_name
    key_id := (h.id (i := 2) (by decide)).symm.trans old.key_id
    key_uid := (h.uid (i := 2) (by decide)).symm.trans old.key_uid
    key_mode := (h.mode (i := 2) (by decide)).symm.trans old.key_mode
    key_parent := (h.parent (i := 2) (by decide)).symm.trans old.key_parent
    key_nlink := (h.nlink (i := 2) (by decide)).symm.trans old.key_nlink
    key_size := (h.size (i := 2) (by decide)).symm.trans old.key_size
    key_name := (h.ino 2 (by decide) 40 80 (by decide)).symm.trans old.key_name
    key_blk := fun j hj => (h.blk 2 j (by decide) hj).symm.trans (old.key_blk j hj)
    key_used := ?_
    excl := ?_
    no_fd := files }
  · intro b hb
    have bounds := bitmapAddr_bounds (show b/64 < 0x40000 by have := old.key_blocks; omega)
    have eq : bitmapWord m (b/64) = bitmapWord n (b/64) :=
      agreeOn_load agree (r := blkBitmapRegion) (by simp [ramfsInvSupport]) bounds.1 bounds.2
    unfold BlkUsed
    rw [← eq]
    exact old.key_used b hb
  · intro i j hi ne hj
    rw [← h.blk i j hi hj]
    exact old.excl i j hi ne hj

theorem BootState.after_files (old : BootState w m) (fr : Frame Metadata m n)
    (files : ∀ j, j < 128 → ¬ (ofKind n j = 1 ∧ ofObj n j = 2)) : BootState w n := by
  have agree := metadata_agreement fr
  refine ⟨old.fs.of_agreeOn agree, protected_after_files old.key agree files,
    old.work.frame (fr.mono ?_), ?_⟩
  · intro a ha
    unfold Window at ha
    exact .inr ⟨by omega,by omega⟩
  · have base : Inside Metadata 0x20d000 8 := ⟨by decide,by decide,fun _ l u => .inl ⟨l,u⟩⟩
    exact (fr.load (n := 64) base).trans old.pool

theorem BootState.tables (old : BootState w m) (fr : Frame Metadata m n)
    (tables : FdTables n) : BootState w n :=
  old.after_files fr (Registry.no_key_fd tables)

theorem boot_no_file (h : Registry.BootFiles 4 m) (k : Nat) (hk : k < 128) :
    ¬ (ofKind m k = 1 ∧ ofObj m k = 2) := by
  rintro ⟨tag,_⟩
  let j : Fin 128 := ⟨k,hk⟩
  have kind : (openFile m j).kind = 1 := by
    rw [Registry.file_kind]
    exact congrArg BitVec.toNat tag
  by_cases active : j.val < 2*4
  · have := (Registry.boot_object h.pipes.files j active).1
    omega
  · rw [file_read] at kind
    dsimp only at kind
    rw [h.unused.kind j (by omega)] at kind
    exact absurd kind (by decide)

theorem BootState.handoff (old : BootState w x.ram) (run : RoleLoader.Handoff x y) :
    BootState w y.ram := by
  apply old.after_files _ (boot_no_file run.files)
  apply run.frame.mono
  rintro a (low | ⟨lo,hi⟩)
  · apply RoleLoader.PipeKeep.low
    unfold Window at low
    omega
  · apply RoleLoader.PipeKeep.high lo
    unfold Window
    omega

end Kernel.Proofs.Direct.FsRun
