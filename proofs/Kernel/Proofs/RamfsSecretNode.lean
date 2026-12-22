import Kernel.Proofs.DirectBytes
import Kernel.Proofs.AllocationMaps
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.Ramfs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

structure SecretNode (m : Ram) : Prop where
  id : memLoad m 0x224b48 64 = 2
  size : memLoad m 0x224b50 64 = 0
  modeUid : memLoad m 0x224b58 64 = 0x41ed
  links : memLoad m 0x224b60 64 = 0x100000000
  refs : memLoad m 0x224b68 32 = 0
  name : Bytes m 0x224b70 6 (fun i => fixedAt (bump (0x20c020+i)))
  nul : memLoad m 0x224b76 8 = 0
  pointers : Bytes m 0x224bb0 8192 (fun _ => 0)

variable {m n : Ram}

theorem SecretNode.dword {a : Addr} {w : BitVec 64} (read : memLoad m a 64 = w)
    (off : Nat) (v : BitVec 32) (bound : off ≤ 4)
    (part : ∀ i : Fin 4, storedByte w (off+i.val) = storedByte v i.val) :
    memLoad m (a + BitVec.ofNat 64 off) 32 = v := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← storedByte_memLoad m a (n := 64) (off+i)
    (by omega),read]
  exact part ⟨i,hi⟩

theorem SecretNode.mode (h : SecretNode m) : memLoad m 0x224b58 32 = 0x41ed :=
  SecretNode.dword h.modeUid 0 0x41ed (by decide) (by decide +kernel)

theorem SecretNode.uid (h : SecretNode m) : memLoad m 0x224b5c 32 = 0 :=
  SecretNode.dword h.modeUid 4 0 (by decide) (by decide +kernel)

theorem SecretNode.parent (h : SecretNode m) : memLoad m 0x224b60 32 = 0 :=
  SecretNode.dword h.links 0 0 (by decide) (by decide +kernel)

theorem SecretNode.nlink (h : SecretNode m) : memLoad m 0x224b64 32 = 1 :=
  SecretNode.dword h.links 4 1 (by decide) (by decide +kernel)

theorem SecretNode.ptr (h : SecretNode m) (j : Nat) (hj : j < 2048) :
    memLoad m (BitVec.ofNat 64 (0x224bb0 + 4*j)) 32 = 0 :=
  (Allocation.zero_field (offset := 4*j) (width := 32) h.pointers (by omega)).ram rfl

theorem SecretNode.frame (h : SecretNode m) (f : Frame (Window 0x224b48 0x2068) m n) :
    SecretNode n := by
  refine ⟨?_,?_,?_,?_,?_,h.name.frame f (by decide) ?_,?_,h.pointers.frame f (by decide) ?_⟩
  · rw [f.load,h.id]
    simp [Inside,Window]; intros; omega
  · rw [f.load,h.size]
    simp [Inside,Window]; intros; omega
  · rw [f.load,h.modeUid]
    simp [Inside,Window]; intros; omega
  · rw [f.load,h.links]
    simp [Inside,Window]; intros; omega
  · rw [f.load,h.refs]
    simp [Inside,Window]; intros; omega
  · intro p hp
    unfold Window at *
    omega
  · rw [f.load,h.nul]
    simp [Inside,Window]; intros; omega
  · intro p hp
    unfold Window at *
    omega

def secretStores (m : Ram) : Ram :=
  let m := memStore m 0x224b48 2#64
  let m := memStore m 0x4292e0 3#64
  let m := memStore m 0x224b58 0x41ed#64
  memStore m 0x224b60 0x100000000#64

theorem secretStores_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x224b48 32 p ∧ ¬ Window 0x4292e0 8 p) m (secretStores m) := by
  unfold secretStores
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
       case refine_2 => simp [Window] <;> intros <;> omega)

theorem secretStores_next (m : Ram) : memLoad (secretStores m) 0x4292e0 64 = 3 := by
  direct_readback [secretStores]

theorem SecretNode.ofName (clear : Bytes m 0x224b48 0x2068 (fun _ => 0))
    (after : Frame (fun p => ¬ Window 0x224b70 7 p) (secretStores m) n)
    (name : Bytes n 0x224b70 6 (fun i => fixedAt (bump (0x20c020+i))))
    (nul : memLoad n 0x224b76 8 = 0) : SecretNode n := by
  have size : memLoad m 0x224b50 64 = 0 :=
    (Allocation.zero_field (offset := 8) (width := 64) clear (by decide)).ram rfl
  have refs : memLoad m 0x224b68 32 = 0 :=
    (Allocation.zero_field (offset := 32) (width := 32) clear (by decide)).ram rfl
  have pointers : Bytes m 0x224bb0 8192 (fun _ => 0) := by
    intro i hi
    have b := clear (104+i) (by omega)
    rw [← Nat.add_assoc] at b
    exact b
  refine ⟨?_,?_,?_,?_,?_,name,nul,?_⟩
  · rw [after.load (by simp [Inside,Window]; intros; omega)]
    direct_readback [secretStores]
  · rw [after.load (by simp [Inside,Window]; intros; omega)]
    direct_readback [secretStores]
    exact size
  · rw [after.load (by simp [Inside,Window]; intros; omega)]
    direct_readback [secretStores]
  · rw [after.load (by simp [Inside,Window]; intros; omega)]
    direct_readback [secretStores]
  · rw [after.load (by simp [Inside,Window]; intros; omega)]
    direct_readback [secretStores]
    exact refs
  · refine (pointers.frame (secretStores_frame m) (by decide) ?_).frame after (by decide) ?_
    all_goals intro p hp; unfold Window at *; omega

end Kernel.Proofs.Direct.Ramfs
