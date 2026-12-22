import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.KernelObjects.Ramfs.Stores

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {u : Inode} {path : Path} {a b : List UInt8}

private theorem nameLength (x : nameAt m u a) (y : nameAt m u b) : a.length ≤ b.length := by
  apply Nat.le_of_not_gt
  intro lt
  have eq := (x.2.2.2 _ lt).symm.trans y.2.2.1
  exact x.2.1 (eq ▸ List.getElem_mem (l := a) lt)

theorem nameUnique (x : nameAt m u a) (y : nameAt m u b) : a = b := by
  refine List.ext_getElem (Nat.le_antisymm (nameLength x y) (nameLength y x)) ?_
  exact fun j h g => (x.2.2.2 j h).symm.trans (y.2.2.2 j g)

theorem field32 (m : Ram) (u : Inode) (off : Nat) (bound : off ≤ 8292) :
    memLoad m (inodeAddr u.val + BitVec.ofNat 64 off) 32 =
      (ramReadU32 m (inode u + BitVec.ofNat 64 off)).toBitVec := by
  apply PrepMap.load32
  rw [fieldAddr_toNat u.isLt (by omega)]
  have := inodeAddr_bounds u.isLt
  omega

theorem parent_read (m : Ram) (u : Inode) :
    parent m u = (inoParent m u.val).toNat := by
  exact congrArg BitVec.toNat (field32 m u 24 (by decide)).symm

theorem nlink_read (m : Ram) (u : Inode) :
    (ramReadU32 m (inode u + 28)).toBitVec = inoNlink m u.val :=
  (field32 m u 28 (by decide)).symm

def Outside (path : Path) : Prop := ¬ ∃ parts, path = [119,111,114,107] :: parts

theorem Outside.init (h : Outside (path ++ [a])) : Outside path := by
  rintro ⟨parts,rfl⟩
  exact h ⟨parts ++ [a],rfl⟩

structure Namespace (m : Ram) : Prop where
  workParent : inoParent m 3 = 0
  workName : memLoad m (inodeAddr 3 + 40) 40 = 0x006b726f77
  linked : ∀ i, 4 ≤ i → i < 256 → inoId m i ≠ 0 → inoNlink m i = 1 →
    3 ≤ (inoParent m i).toNat

theorem Namespace.agree (h : Namespace m) (g : MetaAgree m n) : Namespace n := by
  refine ⟨(g.parent (by decide)).symm.trans h.workParent,
    (g.ino 3 (by decide) 40 40 (by decide)).symm.trans h.workName,?_⟩
  intro i lo hi id links
  rw [← g.parent hi]
  exact h.linked i lo hi (fun eq => id ((g.id hi).symm.trans eq)) ((g.nlink hi).trans links)

theorem atRoot (h : AtPath m path u) (zero : u = 0) : path = [] := by
  cases h with
  | root => rfl
  | child _ _ nz => exact (nz zero).elim

theorem Namespace.bound (h : Namespace m) (look : AtPath m path u) (out : Outside path) :
    u.val < 3 := by
  induction look with
  | root => decide
  | @child base p i name prev dir nonroot gen links up bytes ih =>
    have small := ih out.init
    rw [parent_read] at up
    by_cases lo : 4 ≤ i.val
    · rw [generation_read] at gen
      have linked : inoNlink m i.val = 1 :=
        (nlink_read m i).symm.trans (congrArg UInt32.toBitVec links)
      have := h.linked i.val lo i.isLt gen linked
      omega
    by_cases slot : i = 3
    · subst i
      change (inoParent m 3).toNat = p.val at up
      rw [h.workParent] at up
      have root : p = 0 := Fin.ext up.symm
      have label := nameUnique bytes (b := [119,111,114,107])
        (packedName _ (by decide) (by decide) 0x006b726f77 (by decide) h.workName)
      have start := atRoot prev root
      subst base name
      exact (out ⟨[],rfl⟩).elim
    · have ne : i.val ≠ 3 := fun eq => slot (Fin.ext eq)
      omega

def Fixed (m n : Ram) : Prop :=
  ∀ i, i < 3 → ∀ c bits : Nat, (c + bits / 8 ≤ 32 ∨ 40 ≤ c ∧ c + bits / 8 ≤ 8296) →
    memLoad m (inodeAddr i + BitVec.ofNat 64 c) bits =
      memLoad n (inodeAddr i + BitVec.ofNat 64 c) bits

theorem Fixed.symm (f : Fixed m n) : Fixed n m :=
  fun i hi c bits range => (f i hi c bits range).symm

theorem Fixed.trans (f : Fixed m n) (g : Fixed n r) : Fixed m r :=
  fun i hi c bits range => (f i hi c bits range).trans (g i hi c bits range)

theorem Fixed.of_agree (g : MetaAgree m n) : Fixed m n :=
  fun i hi c bits range => g.ino i (by omega) c bits (by omega)

theorem Fixed.dword (f : Fixed m n) (hu : u.val < 3) (off : Nat) (bound : off ≤ 28) :
    ramReadU32 m (inode u + BitVec.ofNat 64 off) =
      ramReadU32 n (inode u + BitVec.ofNat 64 off) :=
  UInt32.toBitVec_inj.mp ((field32 m u off (by omega)).symm.trans
    ((f u.val hu off 32 (by omega)).trans (field32 n u off (by omega))))

theorem Fixed.gen (f : Fixed m n) (hu : u.val < 3) :
    generation m u = generation n u := by
  rw [generation_read,generation_read]
  have eq := f u.val hu 0 64 (by decide)
  rw [BitVec.add_zero] at eq
  exact eq

theorem Fixed.len (f : Fixed m n) (hu : u.val < 3) :
    size m u = size n u := by
  rw [size_read,size_read]
  exact congrArg BitVec.toNat (f u.val hu 8 64 (by decide))

theorem Fixed.perm (f : Fixed m n) (hu : u.val < 3) : mode m u = mode n u :=
  congrArg UInt32.toNat (f.dword hu 16 (by decide))

theorem Fixed.uid (f : Fixed m n) (hu : u.val < 3) : owner m u = owner n u :=
  congrArg UInt32.toNat (f.dword hu 20 (by decide))

theorem Fixed.name (f : Fixed m n) (hu : u.val < 3) (h : nameAt m u a) :
    nameAt n u a := by
  have same (j : Nat) (hj : j ≤ 60) :
      ramReadByte n (inode u + BitVec.ofNat 64 (40+j)) =
        ramReadByte m (inode u + BitVec.ofNat 64 (40+j)) := by
    have eq := f u.val hu (40+j) 8 (by omega)
    have read (r : Ram) := storedByte_memLoad r (inodeAddr u.val + BitVec.ofNat 64 (40+j))
      (n := 8) 0 (by decide)
    have x := read m
    have y := read n
    rw [eq,BitVec.add_zero] at x
    rw [BitVec.add_zero] at y
    exact y.symm.trans x
  refine ⟨h.1,h.2.1,(same _ h.1).trans h.2.2.1,?_⟩
  intro j hj
  exact (same _ (Nat.le_trans (Nat.le_of_lt hj) h.1)).trans (h.2.2.2 j hj)

theorem Fixed.lookup (f : Fixed m n) (h : Namespace m)
    (look : AtPath m path u) (out : Outside path) : AtPath n path u := by
  induction look with
  | root => exact .root
  | @child base p i name prev dir nonroot gen links up bytes ih =>
    have hi := h.bound (.child prev dir nonroot gen links up bytes) out
    have hp := h.bound prev out.init
    refine .child (ih out.init) ?_ nonroot ?_ ?_ ?_ (f.name hi bytes)
    · rw [← f.perm hp]; exact dir
    · rw [← f.gen hi]; exact gen
    · exact (f.dword hi 28 (by decide)).symm.trans links
    · exact (congrArg UInt32.toNat (f.dword hi 24 (by decide))).symm.trans up

end Kernel.Proofs.Direct.ProcessFiles
