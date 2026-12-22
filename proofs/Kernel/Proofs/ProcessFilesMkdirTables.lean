import Kernel.Proofs.ProcessFilesMkdirPreserve
import Kernel.Proofs.ProcessFilesBirth
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFileRegularOccupied

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.SysSeek (ReadByte rowRead)
open SlotModel.DwordCompare.Write (position)
open Direct.FsRun.Paths (OtherRecords otherInode)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {p : Nat}

theorem Occupied.reads (h : Occupied m) (fr : Frame ReadByte m n) : Occupied n := by
  have lo : Frame FsRun.TableBytes m n := fr.mono fun _ hp => .inl hp
  have metaEq := metaTable lo
  constructor
  · rw [← metaEq.id (i := 0) (by decide)]
    exact h.root
  intro k busy tag u obj
  have kind : ofKind n k.val = ofKind m k.val := rowRead fr k 4 32 (by decide)
  have index : ofObj n k.val = ofObj m k.val := rowRead fr k 8 32 (by decide)
  rw [FsRun.TableBytes.ofile lo] at busy
  rw [kind] at tag
  rw [index] at obj
  rw [← metaEq.id u.isLt]
  exact h.file k busy tag u obj

theorem DirectoryMade.files (h : DirectoryMade m n p) : Frame Registry.fileBytes m n := by
  have bounds := inodeAddr_bounds h.bound
  refine h.other.mono ?_
  intro a ha
  have range : 0x20d000 ≤ a.toNat ∧ a.toNat < 0x222ae0 := by
    rcases ha with ⟨i,slot⟩ | table
    · unfold Window at slot
      omega
    omega
  unfold OtherRecords FsRun.Records Window
  omega

theorem DirectoryMade.keep (h : DirectoryMade m n p) {j : Nat}
    (hj : j < 256) (ne : j ≠ p) : Fields m n j := by
  intro c bits ok
  exact (h.other.load (n := bits) ((otherInode h.bound hj ne).sub c (bits/8) (by omega))).symm

theorem DirectoryMade.live (h : DirectoryMade m n p) (occ : Occupied m) (k : Description)
    (busy : (openFile m k).refs ≠ 0) (tag : ofKind m k.val = 1 ∨ ofKind m k.val = 2)
    (u : Inode) (obj : (ofObj m k.val).toNat = u.val) : Fields m n u.val := by
  apply h.keep u.isLt
  intro eq
  exact occ.file k busy tag u obj (by rw [eq,h.free])

theorem DirectoryMade.occupied (h : DirectoryMade m n p) (occ : Occupied m) : Occupied n := by
  constructor
  · have low := h.pos
    rw [← (h.keep (j := 0) (by decide) (by omega)).id]
    exact occ.root
  intro k busy tag u obj
  have kind : ofKind n k.val = ofKind m k.val :=
    h.files.load (n := 32) ((Registry.ofile_inside k).sub 4 4 (by decide))
  have index : ofObj n k.val = ofObj m k.val :=
    h.files.load (n := 32) ((Registry.ofile_inside k).sub 8 4 (by decide))
  rw [(FsRun.file_headers h.files).1 k] at busy
  rw [kind] at tag
  rw [index] at obj
  rw [← (h.live occ k busy tag u obj).id]
  exact occ.file k busy tag u obj

theorem DirectoryMade.tables (h : DirectoryMade m n p) (occ : Occupied m) (old : Tables m) :
    Tables n := by
  constructor
  · intro u live
    by_cases eq : u.val = p
    · right
      rw [eq]
      exact ⟨h.tag,h.empty⟩
    have f := h.keep u.isLt eq
    rw [← f.id] at live
    have mode : inoMode m u.val = inoMode n u.val := f 16 32 (by decide)
    have size : inoSize m u.val = inoSize n u.val := f 8 64 (by decide)
    unfold Node
    rw [← mode,← size]
    exact old.nodes u live
  intro k busy u obj
  have kind : ofKind n k.val = ofKind m k.val :=
    h.files.load (n := 32) ((Registry.ofile_inside k).sub 4 4 (by decide))
  have index : ofObj n k.val = ofObj m k.val :=
    h.files.load (n := 32) ((Registry.ofile_inside k).sub 8 4 (by decide))
  have cursor : position n k = position m k :=
    h.files.load (n := 64) ((Registry.ofile_inside k).sub 16 8 (by decide))
  rw [(FsRun.file_headers h.files).1 k] at busy
  rw [index] at obj
  have before := old.rows k busy u obj
  have mode (tag : ofKind m k.val = 1 ∨ ofKind m k.val = 2) :
      inoMode m u.val = inoMode n u.val := h.live occ k busy tag u obj 16 32 (by decide)
  unfold Row
  rw [kind,cursor]
  constructor
  · intro reg
    rw [← mode (.inl reg)]
    exact before.1 reg
  intro dir
  rw [← mode (.inr dir)]
  exact before.2 dir

variable [Kernel.Proofs.NetworkConfig]

theorem mkdirTables (live : AtUser Occupied) : AtResult Tables MkdirAt := by
  have both : AtResult (fun r => Tables r ∧ Occupied r) MkdirAt :=
    mkdirPreserved (P := fun r => Tables r ∧ Occupied r)
      (fun fr old => ⟨old.1.frame fr,old.2.reads fr⟩)
      (fun made old => ⟨made.tables old.2 old.1,made.occupied old.2⟩)
  intro w e sig b j i n ip t c ent call stop old
  exact (both ent call stop
    ⟨old,live ent.start.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl⟩).1

end Kernel.Proofs.Direct.ProcessFiles.Regular
