import Kernel.Proofs.KernelObjects.Ramfs.Stores
import Kernel.Proofs.ProcessFilesPaths

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {i j k c : Nat} {a : Addr}

structure Update (m n : Ram) : Prop where
  fixed : Fixed m n
  names : Namespace m → Namespace n

theorem Update.of_agree (g : MetaAgree m n) : Update m n :=
  ⟨.of_agree g,fun h => h.agree g⟩

theorem Update.trans (f : Update m n) (g : Update n r) : Update m r :=
  ⟨f.fixed.trans g.fixed,fun h => g.names (f.names h)⟩

private theorem missed (x : BitVec k) (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + c) (fit : c + k / 8 ≤ 8296)
    (hj : j < 256) {d bits : Nat} (range : d + bits / 8 ≤ 8296)
    (dis : i ≠ j ∨ c + k / 8 ≤ d ∨ d + bits / 8 ≤ c) :
    memLoad (memStore m a x) (inodeAddr j + BitVec.ofNat 64 d) bits =
      memLoad m (inodeAddr j + BitVec.ofNat 64 d) bits := by
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds hj
  have db := fieldAddr_toNat hj (c := d) (by omega)
  exact load_store_apart m x (by omega) (apart_ino hi hj addr db fit range dis)
    (by omega) (Nat.le_refl _)

def InWork (m : Ram) (i : Nat) : Prop :=
  inoId m i ≠ 0 → inoNlink m i = 1 → 3 ≤ (inoParent m i).toNat

private theorem sameLink (x : BitVec k) (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + c) (fit : c + k / 8 ≤ 8296)
    (hj : j < 256)
    (dis : i ≠ j ∨ (8 ≤ c ∧ c + k / 8 ≤ 24) ∨ 32 ≤ c)
    (old : InWork m j) : InWork (memStore m a x) j := by
  have id := missed (m := m) x hi addr fit hj (d := 0) (bits := 64) (by decide) (by omega)
  rw [BitVec.add_zero] at id
  have links : inoNlink (memStore m a x) j = inoNlink m j :=
    missed x hi addr fit hj (d := 28) (bits := 32) (by decide) (by omega)
  have parent : inoParent (memStore m a x) j = inoParent m j :=
    missed x hi addr fit hj (d := 24) (bits := 32) (by decide) (by omega)
  intro used linked
  rw [parent]
  exact old (fun eq => used (id.trans eq)) (links.symm.trans linked)

theorem Update.store (x : BitVec k) (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + c) (fit : c + k / 8 ≤ 8296)
    (fixed : 3 ≤ i ∨ 32 ≤ c ∧ c + k / 8 ≤ 40)
    (work : i ≠ 3 ∨ c + k / 8 ≤ 24 ∨ 28 ≤ c ∧ c + k / 8 ≤ 40 ∨ 45 ≤ c)
    (changed : 4 ≤ i → InWork m i → InWork (memStore m a x) i) :
    Update m (memStore m a x) := by
  constructor
  · intro j hj d bits range
    exact (missed x hi addr fit (by omega : j < 256) (d := d) (bits := bits) (by omega) (by omega)).symm
  intro old
  refine ⟨?_,?_,?_⟩
  · exact (missed x hi addr fit (j := 3) (by decide) (d := 24) (bits := 32)
      (by decide) (by omega)).trans old.workParent
  · exact (missed x hi addr fit (j := 3) (by decide) (d := 40) (bits := 40)
      (by decide) (by omega)).trans old.workName
  intro j lo hj
  by_cases eq : i = j
  · subst j
    exact changed lo (old.linked _ lo hi)
  exact sameLink x hi addr fit hj (.inl eq) (old.linked j lo hj)

theorem Update.other (m : Ram) (x : BitVec k) (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + c) (fit : c + k / 8 ≤ 8296)
    (range : (32 ≤ c ∧ c + k / 8 ≤ 40) ∨ (3 ≤ i ∧ 8 ≤ c ∧ c + k / 8 ≤ 24) ∨
      (4 ≤ i ∧ 32 ≤ c)) : Update m (memStore m a x) :=
  store x hi addr fit (by omega) (by omega) fun _ old =>
    sameLink x hi addr fit hi (by omega) old

theorem Update.parent (m : Ram) (lo : 4 ≤ i) (hi : i < 256) (p : BitVec 32)
    (safe : 3 ≤ p.toNat) : Update m (memStore m (inodeAddr i + 24) p) := by
  apply store p hi (fieldAddr_toNat hi (c := 24) (by decide)) (by decide)
    (.inl (by omega)) (.inl (by omega))
  intro _ _ _ _
  erw [inoParent,read_back m _ p (by decide) (by decide)]
  exact safe

theorem Update.detach (m : Ram) (lo : 4 ≤ i) (hi : i < 256) :
    Update m (memStore m (inodeAddr i + 24) (0#64)) := by
  apply store (0#64) hi (fieldAddr_toNat hi (c := 24) (by decide)) (by decide)
    (.inl (by omega)) (.inl (by omega))
  intro _ _ _ link
  have gone : inoNlink (memStore m (inodeAddr i + 24) (0#64)) i = 0 := by
    unfold inoNlink
    rw [memStore_zero_split, BitVec.add_assoc]
    exact read_back _ _ _ (by decide) (by decide)
  exact False.elim ((by decide : (0#32) ≠ 1) (gone.symm.trans link))

theorem Update.identify (m : Ram) (lo : 4 ≤ i) (hi : i < 256) (v : BitVec 64)
    (safe : v = 0 ∨ inoNlink m i ≠ 1) :
    Update m (memStore m (inodeAddr i) v) := by
  have ip : (inodeAddr i).toNat = (inodeAddr i).toNat + 0 := rfl
  apply store v hi ip (by decide) (.inl (by omega)) (.inl (by omega))
  intro _ _ used link
  rw [inoId,word64_at] at used
  erw [inoNlink,missed v hi ip (by decide) hi (d := 28) (bits := 32) (by decide)
    (.inr (.inl (by decide)))] at link
  exact ((safe.resolve_left used) link).elim

end Kernel.Proofs.Direct.ProcessFiles
