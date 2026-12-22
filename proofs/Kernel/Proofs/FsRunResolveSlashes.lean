import Kernel.Proofs.FsRunResolveLocals

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Slashes (m : Ram) (a : Addr) (k r : Nat) : Prop where
  le : k ≤ r
  small : r < 256
  run : ∀ l, k ≤ l → l < r → memLoad m (a+bump l) 8 = 0x2f
  stop : memLoad m (a+bump r) 8 ≠ 0x2f

variable {m n : Ram} {a : Addr} {j k r : Nat}

theorem Buffer.input (buf : Buffer a) (hk : k < 256) : Inside Inputs (a+bump k) 1 :=
  (buf.area.sub k 1 (by omega)).mono fun _ => Workspace.input

theorem Terminated.test (h : Terminated m a j) (le : k ≤ j) :
    memLoad m (a+bump k) 8 = 0 ↔ k = j := by
  by_cases e : k = j
  · subst k
    exact ⟨fun _ => rfl,fun _ => Direct.PrepParams.byte_load h.nul⟩
  obtain ⟨b,byte,nz⟩ := h.before k (by omega)
  rw [Direct.PrepParams.byte_load byte]
  exact ⟨fun eq => (nz (UInt8.toBitVec_inj.mp eq)).elim,fun eq => (e eq).elim⟩

theorem Terminated.slashes (h : Terminated m a j) (le : k ≤ j) :
    ∃ r, r ≤ j ∧ Slashes m a k r := by
  have small := h.small
  suffices ∀ fuel, j ≤ k+fuel → ∃ r, r ≤ j ∧ Slashes m a k r from this j (by omega)
  intro fuel
  induction fuel generalizing k with
  | zero =>
    intro bound
    have nul := (h.test le).mpr (by omega)
    exact ⟨k,le,Nat.le_refl _,by omega,by intros; omega,by rw [nul]; decide⟩
  | succ fuel ih =>
    intro bound
    by_cases slash : memLoad m (a+bump k) 8 = 0x2f
    · have lt : k < j := by
        apply Nat.lt_of_le_of_ne le
        intro bad
        have eq := (h.test le).mpr (by omega)
        rw [eq] at slash
        exact (by decide : (0 : BitVec 8) ≠ 0x2f) slash
      obtain ⟨r,hr,tail⟩ := ih (k := k+1) lt (by omega)
      have next := tail.le
      refine ⟨r,hr,by omega,tail.small,?_,tail.stop⟩
      intro l lo hi
      by_cases eq : l = k
      · rw [eq]; exact slash
      · exact tail.run l (by omega) hi
    · exact ⟨k,le,Nat.le_refl _,by omega,by intros; omega,slash⟩

theorem Slashes.frame (h : Slashes m a k r) (buf : Buffer a)
    (fr : Frame (Window a.toNat 256) m n) : Slashes n a k r := by
  have hi := buf.2
  have lo := buf.1
  have bound := h.small
  have eq (l : Nat) (hl : l ≤ r) : memLoad n (a+bump l) 8 = memLoad m (a+bump l) 8 := by
    apply fr.load
    exact Inside.plus (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩
  refine ⟨h.le,h.small,fun l left right => (eq l (by omega)).trans (h.run l left right),?_⟩
  rw [eq r (Nat.le_refl _)]
  exact h.stop

theorem Slashes.tail (h : Slashes m a k r) (more : k < r) : Slashes m a (k+1) r :=
  ⟨more,h.small,fun l lo hi => h.run l (by omega) hi,h.stop⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
