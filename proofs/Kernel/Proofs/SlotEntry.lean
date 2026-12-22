import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open SlotMap
structure Caller (s : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x2050c0
  sp : x.regs[4] = 0x123ffb8
  arg : x.regs[7] = bump s.val
  src : Source x.ram
  ret : memLoad x.ram 0x123ffb8 64 = 0x2089c7

def saved (x : View) := memStore (memStore (memStore
  x.ram 0x123ffb0 x.regs[5]) 0x123ffa8 x.regs[14]) 0x123ffa0 x.regs[3]

structure Entered (s : Fin 16) (x y : View) : Prop where
  clear : Clear s y 0 y
  regs : KeepsRegs [0,3,4,5,14] x.regs y.regs
  flags : y.flags = x.flags
  mem : y.ram = saved x

variable {s : Fin 16} {x y : View}

theorem move_low {k : Nat} (hk : k < 2^32) :
    ((bump k).setWidth 32).setWidth 64 = bump k := by
  apply BitVec.setWidth_setWidth_eq_self
  change (bump k).toNat < 4294967296
  rw [bump,addr_nat (by omega)]
  exact hk

theorem slot_add (s : Fin 16) :
    (bump s.val <<< 3) + 0x20d120#64 = 0x20d120#64 + BitVec.ofNat 64 (8*s.val) := by
  rw [scaled,BitVec.add_comm]

theorem saved_frame (x : View) : Frame (fun p => ¬Window 0x123ffa0 24 p) x.ram (saved x) := by
  direct_frame [saved]

theorem slot_input (s : Fin 16) :
    Inside Inputs (0x20d120 + BitVec.ofNat 64 (8*s.val)) 8 := by
  apply Inside.plus
  · simp; omega
  · decide
  intro p lo hi
  right; right; left
  simp [inData] at *
  omega

theorem load_slot (h : Caller s x) :
    memLoad (saved x) (0x20d120 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotPml4 s := by
  apply (h.src.frame (saved_frame x |>.mono ?_)).slot s |>.read
  intro p hp
  unfold stable at hp
  unfold Window
  omega

theorem enter (h : Caller s x) : Cert 8 x (Entered s x) := by
  have mov := move_low (k := s.val) (by omega)
  have input := slot_input s
  apply Cert.atPc h.pc
  slot_entry [h.sp,h.arg,mov,slot_add]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,KeepsRegs.refl _ _,?_,?_,Frame.refl _⟩,?_,rfl,?_⟩
  · simpa [saved] using load_slot h
  · simp
  · simp [delta,bump]
  · exact ⟨_,StatusFlags.store_ofRFLAGS _ |>.symm⟩
  · intro p hp
    omega
  · intro j hj keep
    simp at keep
    obtain ⟨n0,n3,n4,n5,n14⟩ := keep
    simp [Ne.symm n0,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n14]
  · rfl

end Kernel.Proofs.Direct.SlotInit
