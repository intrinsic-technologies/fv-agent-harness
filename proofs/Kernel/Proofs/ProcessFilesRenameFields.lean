import Kernel.Proofs.ProcessFilesRenameName
import Kernel.Proofs.ProcessFilesDomainFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles (Fields generation_read parent_read nlink_read)
open Paths (nameOutside)
open Paths.Remove (Room Change)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {o t j d i : Nat} {u : Inode}

theorem NameStores.change (h : NameStores o m j n) (lo : 4 ≤ o) (ho : o < 256) :
    Change o 0x123fed8 m n := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  induction h with
  | limit => exact nameChange lo ho room (j := 60) (by decide) _
  | nul hj _ => exact nameChange lo ho room (Nat.le_of_lt hj) _
  | step hj _ _ ih => exact (nameChange lo ho room (Nat.le_of_lt hj) _).trans ih

private theorem prepared (h : (t = 0xffffffff ∧ n = m) ∨ Released m t n)
    (hi : i < 256) (ne : t ≠ i) : Fields m n i := by
  rcases h with ⟨_,rfl⟩ | ⟨_,ht,r,fr,ch,_⟩
  · exact fun _ _ _ => rfl
  exact fun c bits fit => (Fields.table fr.table hi c bits fit).trans (changeOther ch ht hi ne c bits fit)

theorem Edited.other (edit : Edited m o t d n) (lo : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (hi : i < 256) (a : o ≠ i) (b : t ≠ i) : Fields m n i := by
  obtain ⟨r,prep,stores⟩ := edit
  have par : Change o 0x123fed8 r (parentRam r o d) :=
    parentChange lo ho ⟨by decide,by decide⟩ (BitVec.ofNat 32 d) (by simp; omega)
  have ch := par.trans (stores.change lo ho)
  exact fun c bits fit => (prepared prep hi b c bits fit).trans (changeOther ch ho hi a c bits fit)

private theorem header (m : Ram) (ho : o < 256) (d : Nat) :
    inoId (parentRam m o d) o = inoId m o ∧
    inoNlink (parentRam m o d) o = inoNlink m o ∧
    inoParent (parentRam m o d) o = BitVec.ofNat 32 d := by
  have bounds := inodeAddr_bounds ho
  have dir : (inodeAddr o + 24).toNat = (inodeAddr o).toNat + 24 :=
    fieldAddr_toNat ho (c := 24) (by decide)
  have link : (inodeAddr o + 28).toNat = (inodeAddr o).toNat + 28 :=
    fieldAddr_toNat ho (c := 28) (by decide)
  refine ⟨?_,?_,read_back m (inodeAddr o + 24) (BitVec.ofNat 32 d) (by decide) (by decide)⟩
  · exact read_past m (inodeAddr o + 24) (BitVec.ofNat 32 d) (inodeAddr o) 64
      (by unfold Separate; omega)
  exact read_past m (inodeAddr o + 24) (BitVec.ofNat 32 d) (inodeAddr o + 28) 32
    (by unfold Separate; omega)

theorem Edited.source (edit : Edited m u.val t d n) (ne : t ≠ u.val) (hd : d < 256) :
    generation m u = generation n u ∧
    ramReadU32 m (inode u + 28) = ramReadU32 n (inode u + 28) ∧
    parent n u = d := by
  obtain ⟨r,prep,stores⟩ := edit
  have ho := u.isLt
  have fields := prepared prep ho ne
  have lim := inodeAddr_bounds ho
  have head : Inside (nameOutside u.val) (inodeAddr u.val) 32 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold nameOutside Window
    omega
  obtain ⟨id,links,up⟩ := header r ho d
  have names := stores.frame ho
  have gen := names.load (n := 64) (head.sub 0 8 (by decide))
  rw [BitVec.add_zero] at gen
  have count : inoNlink n u.val = inoNlink r u.val :=
    (names.load (n := 32) (head.sub 28 4 (by decide))).trans links
  have par : inoParent n u.val = BitVec.ofNat 32 d :=
    (names.load (n := 32) (head.sub 24 4 (by decide))).trans up
  refine ⟨?_,?_,?_⟩
  · rw [generation_read,generation_read]
    exact fields.id.trans (gen.trans id).symm
  · apply UInt32.toBitVec_inj.mp
    rw [nlink_read,nlink_read,count,fields.links]
  rw [parent_read,par,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
