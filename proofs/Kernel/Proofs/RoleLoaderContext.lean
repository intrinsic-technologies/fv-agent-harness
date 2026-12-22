import Kernel.Proofs.RoleLoaderFields
import Kernel.Proofs.RoleLoaderStatic

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def tf (i : Fin 16) : Addr := proc i + 0x200

def cell (i : Fin 16) (j : Nat) : Addr := tf i + BitVec.ofNat 64 (8*j)

def initialWord (entry sp : Addr) (j : Nat) : Addr :=
  if j = 17 then entry else if j = 18 then 0x2b else if j = 19 then 2
  else if j = 20 then sp else if j = 21 then 0x23 else 0

def reset (m : Ram) (i : Fin 16) (entry sp : Addr) : Ram :=
  let m := memStore m (cell i 17) entry
  let m := memStore m (cell i 20) sp
  let m := memStore m (cell i 18) 0x2b#64
  let m := memStore m (cell i 21) 0x23#64
  let m := memStore m (cell i 19) 2#64
  memStore m (cell i 28) 0#64

def SavedRegion (i : Fin 16) (p : Addr) : Prop :=
  Window ((proc i).toNat + 0x200) 176 p ∨ Window ((proc i).toNat + 0x2d8) 16 p

structure Saved (m : Ram) (i : Fin 16) (entry sp : Addr) : Prop where
  words : ∀ j < 22, memLoad m (cell i j) 64 = initialWord entry sp j
  root : memLoad m (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i
  fs : memLoad m (proc i + 0x2e0) 64 = 0

def ContextRegion (i : Fin 16) (p : Addr) : Prop :=
  SavedRegion i p ∨ Window (proc i).toNat 512 p ∨ Window ((proc i).toNat + 0x2cc) 4 p

structure Context (m : Ram) (i : Fin 16) (entry sp : Addr) : Prop extends Saved m i entry sp where
  fx : Fx m (proc i)
  mode : memLoad m (proc i + 0x2cc) 32 = 1

variable {m t : Ram} {i : Fin 16} {entry sp : Addr} {j k : Nat}

theorem cell_nat (i : Fin 16) (hj : j ≤ 28) :
    (cell i j).toNat = (proc i).toNat + 512 + 8*j := by
  have := proc_nat i
  have htf : (tf i).toNat = (proc i).toNat + 512 := addr_sum _ 512 (by omega)
  rw [cell,addr_sum _ _ (by omega),htf]

theorem cell_root (i : Fin 16) : cell i 27 = proc i + 0x2d8 := by
  rw [cell,tf,BitVec.add_assoc]
  rfl

theorem cell_fs (i : Fin 16) : cell i 28 = proc i + 0x2e0 := by
  rw [cell,tf,BitVec.add_assoc]
  rfl

theorem cell_inside (i : Fin 16) (hj : j < 22 ∨ j = 27 ∨ j = 28) :
    Inside (SavedRegion i) (cell i j) 8 := by
  have := proc_nat i
  unfold Inside
  rw [cell_nat i (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro p hp hq
  unfold SavedRegion Window
  omega

theorem cell_write (m : Ram) (i : Fin 16) (v : Addr) (hj : j ≤ 28) (hk : k ≤ 28) :
    memLoad (memStore m (cell i k) v) (cell i j) 64 =
      if j = k then v else memLoad m (cell i j) 64 := by
  by_cases eq : j = k
  · rw [ite_eq_left eq,eq,word64_at]
  · rw [ite_eq_right eq]
    apply read_past
    have := proc_nat i
    unfold Separate
    rw [cell_nat i hj,cell_nat i hk]
    omega

theorem reset_read (m : Ram) (i : Fin 16) (entry sp : Addr) (hj : j ≤ 28) :
    memLoad (reset m i entry sp) (cell i j) 64 =
      if j = 28 then 0 else if j = 19 then 2 else if j = 21 then 0x23
      else if j = 18 then 0x2b else if j = 20 then sp else if j = 17 then entry
      else memLoad m (cell i j) 64 := by
  unfold reset
  iterate 6 rw [cell_write _ _ _ hj (by decide)]
  rfl

theorem reset_saved (entry sp : Addr)
    (clear : Bytes m (tf i).toNat 176 (fun _ => 0))
    (root : memLoad m (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i) :
    Saved (reset m i entry sp) i entry sp := by
  constructor
  · intro j hj
    have blank : memLoad m (cell i j) 64 = 0 := by
      have h := Allocation.zero_field (width := 64) (offset := 8*j) clear (by omega)
      rw [bump,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
      exact h.ram rfl
    rw [reset_read m i entry sp (by omega),blank]
    have splitAt : j < 17 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases splitAt with low | rfl | rfl | rfl | rfl | rfl
    · simp (disch := omega) only [initialWord,ite_eq_right]
    all_goals rfl
  · rw [← cell_root,reset_read m i entry sp (by decide)]
    change memLoad m (cell i 27) 64 = _
    rw [cell_root,root]
  · rw [← cell_fs,reset_read m i entry sp (by decide)]
    rfl

theorem Saved.frame (h : Saved m i entry sp) (hf : Frame (SavedRegion i) m t) :
    Saved t i entry sp := by
  refine ⟨fun j hj => (hf.load (cell_inside i (.inl hj))).trans (h.words j hj),?_,?_⟩
  · rw [← cell_root,hf.load (cell_inside i (j := 27) (by decide)),cell_root,h.root]
  · rw [← cell_fs,hf.load (cell_inside i (j := 28) (by decide)),cell_fs,h.fs]

theorem set_mode (saved : Saved m i entry sp) (fx : Fx m (proc i)) :
    Context (memStore m (proc i + 0x2cc) 1#32) i entry sp := by
  have := proc_nat i
  have pos : (proc i + 0x2cc).toNat = (proc i).toNat + 0x2cc :=
    addr_sum _ 0x2cc (by omega)
  have keep : Frame (fun p => SavedRegion i p ∨ Window (proc i).toNat 512 p) m
      (memStore m (proc i + 0x2cc) 1#32) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    unfold SavedRegion Window at hp
    omega
  refine ⟨saved.frame (keep.mono fun _ hp => .inl hp),?_,read_back _ _ _ rfl (by decide)⟩
  intro j hj
  refine (keep _ (.inr ?_)).trans (fx j hj)
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem Context.frame (h : Context m i entry sp) (hf : Frame (ContextRegion i) m t) :
    Context t i entry sp := by
  have := proc_nat i
  refine ⟨h.toSaved.frame (hf.mono fun _ hp => .inl hp),?_,(hf.load ?_).trans h.mode⟩
  · intro j hj
    refine (hf _ (.inr (.inl ?_))).trans (h.fx j hj)
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  · have pos : (proc i + 0x2cc).toNat = (proc i).toNat + 0x2cc :=
      addr_sum _ 0x2cc (by omega)
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact .inr (.inr (by unfold Window; omega))

end Kernel.Proofs.Direct.RoleLoader
