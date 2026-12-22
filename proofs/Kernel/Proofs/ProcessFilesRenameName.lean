import Kernel.Proofs.ProcessFilesRenameData
import Kernel.Proofs.ProcessPathSemantics

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open Paths (nameUpdate nameFrame nameOutside)
open Resolve (nameField)
open ProcessPath (Name)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {o j k d t : Nat} {name : List UInt8}

theorem NameStores.frame (run : NameStores o m j n) (ho : o < 256) :
    Frame (nameOutside o) m n := by
  induction run with
  | limit => exact nameFrame _ _ ho (j := 60) (by decide)
  | nul hj _ => exact nameFrame _ _ ho (Nat.le_of_lt hj)
  | step hj _ _ ih => exact (nameFrame _ _ ho (Nat.le_of_lt hj)).trans ih

private theorem buffer (nm : Name m 0x629540 name)
    (fr : Frame (Window 0x629540 61) m n) : Name n 0x629540 name := by
  have area : Inside (Window 0x629540 61) 0x629540 61 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have bound := nm.bound
  refine ⟨nm.nonempty,bound,nm.clean,?_,?_⟩
  · intro k hk
    exact (fr.load (n := 8) (area.sub k 1 (by omega))).trans (nm.bytes k hk)
  exact (fr.load (n := 8) (area.sub name.length 1 (by omega))).trans nm.nul

private theorem earlier (m : Ram) (v : BitVec 8) (ho : o < 256) (hj : j ≤ 60) (hk : k < j) :
    memLoad (nameUpdate m o j v) (nameField o + bump k) 8 =
      memLoad m (nameField o + bump k) 8 := by
  have := inodeAddr_bounds ho
  have := Resolve.field_toNat ho (k := k) (by omega)
  have := Resolve.field_toNat ho (k := j) (by omega)
  exact read_past m (nameField o + bump j) v (nameField o + bump k) 8 (by unfold Separate; omega)

private theorem readName (m : Ram) (u : Inode) (k : Nat) :
    ramReadByte m (inode u + BitVec.ofNat 64 (40+k)) =
      storedByte (memLoad m (nameField u.val + bump k) 8) 0 := by
  have eq : nameField u.val + bump k = inodeAddr u.val + BitVec.ofNat 64 (40+k) := by
    unfold nameField bump
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [eq]
  have load := storedByte_memLoad m (inodeAddr u.val + BitVec.ofNat 64 (40+k)) (n := 8) 0 (by decide)
  rw [BitVec.add_zero] at load
  exact load.symm

private def Copied (m : Ram) (o j : Nat) (name : List UInt8) : Prop :=
  ∀ k, k < j → ∀ hk : k < name.length,
    memLoad m (nameField o + bump k) 8 = name[k].toBitVec

private theorem finishName (ho : o < 256) (nm : Name m 0x629540 name)
    (prev : Copied m o j name) (eq : j = name.length) :
    nameAt (nameUpdate m o j 0) ⟨o,ho⟩ name := by
  subst j
  refine ⟨nm.bound,nm.clean,?_,?_⟩
  · rw [readName]
    exact (congrArg (fun v : BitVec 8 => storedByte v 0)
      (read_back m (nameField o + bump name.length) (0#8) (by decide) (by decide))).trans rfl
  intro k hk
  rw [readName,earlier m 0 ho nm.bound hk,prev k hk hk]
  apply UInt8.toNat_inj.mp
  simp [storedByte]

private theorem NameStores.copy (run : NameStores o m j n) (ho : o < 256)
    (nm : Name m 0x629540 name) (le : j ≤ name.length) (prev : Copied m o j name) :
    nameAt n ⟨o,ho⟩ name := by
  induction run with
  | limit => exact finishName ho nm prev (Nat.le_antisymm le nm.bound)
  | @nul a k small zero =>
    apply finishName ho nm prev
    refine Nat.le_antisymm le (Nat.le_of_not_gt ?_)
    intro lt
    rw [newByte,BitVec.add_comm] at zero
    have eq : name[k] = 0 := UInt8.toBitVec_inj.mp ((nm.bytes k lt).symm.trans zero)
    exact nm.clean (eq ▸ List.getElem_mem (l := name) lt)
  | @step a b k small live _ ih =>
    have lt : k < name.length := by
      apply Nat.lt_of_le_of_ne le
      intro eq
      apply live
      rw [newByte,BitVec.add_comm,eq]
      exact nm.nul
    have src : newByte a k = name[k].toBitVec := by
      rw [newByte,BitVec.add_comm]
      exact nm.bytes k lt
    refine ih (buffer nm ?_) lt ?_
    · refine (nameFrame _ _ ho (Nat.le_of_lt small)).mono ?_
      intro p hp
      have := inodeAddr_bounds ho
      unfold Window at hp
      unfold nameOutside Window
      omega
    intro l hl old
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with eq | before
    · subst l
      exact (read_back a (nameField o + bump k) (newByte a k) (by decide) (by decide)).trans src
    exact (earlier a (newByte a k) ho (Nat.le_of_lt small) before).trans (prev l before old)

theorem Edited.nameWritten (edit : Edited m o t d n) (ho : o < 256)
    (nm : Name m 0x629540 name) : nameAt n ⟨o,ho⟩ name := by
  obtain ⟨a,prep,stores⟩ := edit
  have first : Frame (Window 0x629540 61) m a := by
    rcases prep with ⟨_,rfl⟩ | ⟨_,ht,r,fr,ch,_⟩
    · exact .refl _
    have pre : Frame (Window 0x629540 61) m r := by
      rcases fr with rfl | rfl
      · exact .refl _
      exact (callFrame _).mono fun _ hp => by unfold Window at *; omega
    refine pre.trans (ch.frame.mono ?_)
    intro p hp
    have := inodeAddr_bounds ht
    unfold Window at hp
    unfold Paths.Remove.Untouched Window
    simp only [BitVec.reduceToNat]
    omega
  have := inodeAddr_bounds ho
  have := fieldAddr_toNat ho (c := 24) (by decide)
  refine stores.copy ho (buffer nm ?_) (Nat.zero_le _) (fun _ h => by omega)
  refine Frame.afterWrite _ _ _ first (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
