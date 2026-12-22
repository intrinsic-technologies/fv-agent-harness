import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open SlotMap

def skeleton (s : Fin 16) : Image :=
  put (put (put (put (put (put blank
    0 0 (link s 1)) 0 256 0x1a02023)
    1 0 0x1a04023) 1 2 0x1a06023) 1 3 0x1a07023) 1 4 (link s 2)

def leaves (s : Fin 16) (k : Nat) : Image := fun p i =>
  if p = 2 ∧ i.val < k then link s (3+i.val) else skeleton s p i

def huge (s : Fin 16) (k : Nat) : Image := fun p i =>
  if p = 1 ∧ 8 ≤ i.val ∧ i.val < 8+k then link s (35+(i.val-8)) else leaves s 32 p i

variable {s : Fin 16} {k : Nat}

theorem leaves_zero (s : Fin 16) : leaves s 0 = skeleton s := by
  funext p i
  simp [leaves]

theorem huge_zero (s : Fin 16) : huge s 0 = leaves s 32 := by
  funext p i
  exact ite_eq_right (by omega)

theorem leaf_step (s : Fin 16) (h : k < 32) :
    put (leaves s k) 2 ⟨k,by omega⟩ (link s (3+k)) = leaves s (k+1) := by
  funext p i
  unfold put leaves
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    exact (ite_eq_left (by simp)).symm
  · rename_i neg
    simp only [Fin.ext_iff] at neg
    congr 1
    exact propext (by omega)

theorem huge_step (s : Fin 16) (h : k < 32) :
    put (huge s k) 1 ⟨8+k,by omega⟩ (link s (35+k)) = huge s (k+1) := by
  funext p i
  unfold put huge
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    simp
  · rename_i neg
    simp only [Fin.ext_iff] at neg
    congr 1
    exact propext (by omega)

theorem finish (s : Fin 16) : huge s 32 = initialWord s 0x1a02023 shared := by
  funext p i
  simp only [huge,leaves,skeleton,put,blank,initialWord,nextPage,shared,Fin.ext_iff,
    Fin.val_zero,show (256 : Fin 512).val = 256 from rfl,
    show (2 : Fin 512).val = 2 from rfl,show (3 : Fin 512).val = 3 from rfl,
    show (4 : Fin 512).val = 4 from rfl,Nat.reduceAdd]
  by_cases hp : p = 0
  · subst p
    by_cases h : i.val = 0 <;> simp [h]
  by_cases hp' : p = 1
  · subst p
    by_cases h : i.val = 4
    · simp [h]
    by_cases hl : 8 ≤ i.val ∧ i.val < 40
    · simp [h,hl]
    simp [h,hl]
    repeat' first | rfl | omega | split
  simp [hp,hp']
  split <;> rfl

structure Written (s : Fin 16) (m : Ram) (f : Image) (n : Ram) : Prop where
  words : Contents s n f
  frame : Frame (fun a => ¬pages s a) m n

variable {m n : Ram} {f : Image} {p : Nat}

theorem blank_start (h : cleared s 67 m) : Written s m blank m := ⟨h,Frame.refl _⟩

theorem Written.write (h : Written s m f n) (p : Nat) (hp : p < 67) (i : Fin 512) (v : Addr) :
    Written s m (put f p i v) (memStore n (cell s p i) v) :=
  ⟨h.words.write hp i v,h.frame.trans (store_frame n s hp i v)⟩

theorem Written.source (h : Written s m f n) (src : Source m) : Source n :=
  src.frame (h.frame.mono (stable_off s))

end Kernel.Proofs.Direct.SlotInit
