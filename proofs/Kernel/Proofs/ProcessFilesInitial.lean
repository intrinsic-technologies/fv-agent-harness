import Kernel.Proofs.ProcessFilesOutside
import Kernel.Proofs.RoleLoaderThree

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {m n : Ram} {len : Nat} {x y z t : View}

def InitialBytes (p : Addr) : Prop :=
  0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e8 ∧
  ¬ Window 0x222b00 4 p ∧ ¬ Window 0x228c38 4 p

structure Initial (m : Ram) : Prop where
  workParent : inoParent m 3 = 0
  workName : memLoad m (inodeAddr 3 + 40) 40 = 0x006b726f77
  free : ∀ i, 4 ≤ i → i < 256 → inoId m i = 0
  empty : ∀ v : Inode, v.val < 2 → size m v = 0
  rootModeUid : memLoad m 0x222af0 64 = 0x41ed
  workModeUid : memLoad m 0x228c28 64 = 0x2000041ed
  next : memLoad m 0x4292e0 64 = 5
  origin : ∃ len r, Ramfs.Installed len r ∧
    Frame (fun p => InitialBytes p ∧
      ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) r m

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.installed (h : Ramfs.Installed len m) : Initial m :=
  ⟨h.work.parent,ProcessFiles.workName h.work,fun _ lo hi => (h.unused lo hi).1,fun _ => initialEmpty h,
    h.root.modeUid,h.work.modeUid,h.next,len,m,h,.refl _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.workEmpty (h : Initial m) : size m 3 = 0 := by
  obtain ⟨_,r,init,fr⟩ := h.origin
  have cell : Inside (fun p => InitialBytes p ∧
      ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p) 0x228c20 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    constructor
    · unfold InitialBytes Window
      omega
    intro q _
    unfold Window
    by_cases hq : q < 3 <;> omega
  have zero : inoSize m (3 : Inode).val = 0 :=
    (fr.load (n := 64) cell).trans init.work.size
  rw [size_read,zero]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.names (h : Initial m) : Namespace m :=
  ⟨h.workParent,h.workName,fun i lo hi nz => (nz (h.free i lo hi)).elim⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.frame (h : Initial m) (fr : Frame InitialBytes m n) : Initial n := by
  have parent : Inside InitialBytes (inodeAddr 3 + 24) 4 := by
    change Inside InitialBytes 0x228c30 4
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold InitialBytes Window
    omega
  have name : Inside InitialBytes (inodeAddr 3 + 40) 5 := by
    change Inside InitialBytes 0x228c40 5
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold InitialBytes Window
    omega
  have root : Inside InitialBytes 0x222af0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold InitialBytes Window
    omega
  have work : Inside InitialBytes 0x228c28 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold InitialBytes Window
    omega
  have counter : Inside InitialBytes 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold InitialBytes Window
    omega
  obtain ⟨len,old,initial,origin⟩ := h.origin
  refine ⟨(fr.load (n := 32) parent).trans h.workParent,
    (fr.load (n := 40) name).trans h.workName,?_,?_,
    (fr.load (n := 64) root).trans h.rootModeUid,(fr.load (n := 64) work).trans h.workModeUid,
    (fr.load (n := 64) counter).trans h.next,len,old,initial,
    origin.trans (fr.mono fun _ hp => hp.1)⟩
  · intro i lo hi
    refine (fr.load (n := 64) ?_).trans (h.free i lo hi)
    unfold Inside
    rw [inodeAddr_toNat hi]
    refine ⟨by omega,by omega,?_⟩
    intro p l u
    unfold InitialBytes Window
    omega
  · intro v hv
    refine Eq.trans ?_ (h.empty v hv)
    rw [size_read,size_read]
    apply congrArg BitVec.toNat
    unfold inoSize
    apply fr.load
    unfold Inside
    have off : (inodeAddr v.val + 8).toNat = (inodeAddr v.val).toNat + 8 :=
      fieldAddr_toNat v.isLt (c := 8) (by decide)
    rw [off,inodeAddr_toNat v.isLt]
    refine ⟨by omega,by omega,?_⟩
    intro p l u
    unfold InitialBytes Window
    rcases (show v.val = 0 ∨ v.val = 1 by omega) with eq | eq <;> omega

theorem initialLoader (roles : RoleLoader.Three w x y) (set : RoleLoader.Directory y z)
    (handoff : RoleLoader.Handoff z t) : Frame InitialBytes x.ram t.ram := by
  refine (roles.frame.mono ?_).trans ((set.frame.mono ?_).trans (handoff.frame.mono ?_))
  · intro p h
    exact .inl ⟨.inr (.inr (.inl ⟨h.1,by have := h.2.1; omega⟩)),h.2.2.1⟩
  · intro p h
    refine ⟨h.2.2.1,h.2.2.2,?_⟩
    have := h.1
    unfold Window
    omega
  · intro p h
    apply RoleLoader.PipeKeep.high h.1
    have := h.2.1
    unfold Window
    omega

end Kernel.Proofs.Direct.ProcessFiles
