import Kernel.Proofs.UserImageRunCapSites
import Kernel.Proofs.Loop
import Kernel.Proofs.SlotMapGeometry

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def hugePages (s : Fin 16) : Nat := hugeBytes s / hugePageSize

theorem hugePages_bound (s : Fin 16) : hugePages s ≤ 16384 := by
  have h := Nat.min_le_left (32 * 2^30) (c6iMetalLayout.slotSize s - userWindowSize)
  unfold hugePages hugeBytes hugePageSize
  omega

theorem hugePages_fit (s : Fin 16) (j : Nat) :
    j < hugePages s ↔ j * hugePageSize + hugePageSize ≤ hugeBytes s := by
  unfold hugePages hugePageSize
  omega

theorem slot_nonempty (s : Fin 16) :
    condHolds 3#4 (cmpSpec (bump (c6iMetalLayout.slotSize s)) 0x4000001#64) = true := by
  have h : ∀ t : Fin 16,
      condHolds 3#4 (cmpSpec (bump (c6iMetalLayout.slotSize t)) 0x4000001#64) = true := by
    decide
  exact h s

def available (s : Fin 16) : Addr :=
  (bump (c6iMetalLayout.slotSize s) + 0xfffffffffc000000#64) >>> 21

theorem clamp (s : Fin 16) :
    (if condHolds 2#4 (cmpSpec (available s) 0x4000#64) then available s else 0x4000#64) =
      bump (hugePages s) := by
  have h : ∀ t : Fin 16,
      (if condHolds 2#4 (cmpSpec (available t) 0x4000#64) then available t else 0x4000#64) =
        bump (hugePages t) := by decide
  exact h s

theorem slot_cast (s : Fin 16) :
    (BitVec.ofNat 32 s.val).setWidth 64 = bump s.val := by
  have h : ∀ t : Fin 16, (BitVec.ofNat 32 t.val).setWidth 64 = bump t.val := by decide
  exact h s

theorem size_address (s : Fin 16) :
    (bump s.val <<< 3) + 0x20d0a0#64 = 0x20d0a0#64 + BitVec.ofNat 64 (8*s.val) := by
  rw [scaled, BitVec.add_comm]

theorem size_input (s : Fin 16) :
    Inside Inputs (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 8 := by
  apply Inside.plus
  · simp; omega
  · decide
  intro p lo hi
  right; right; left
  simp [inData] at *
  omega

structure Capacity (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20bb72
  index : y.regs[0] = bump s.val
  limit : y.regs[1] = bump (hugePages s)
  keep : KeepsRegs [0,1,2] x.regs y.regs
  mem : y.ram = x.ram

theorem capacity {x : View} {s : Fin 16} (pc : x.pc = 0x20bb40)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 s.val)
    (size : WordAt x.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val))
      (bump (c6iMetalLayout.slotSize s))) : Cert 9 x (Capacity s x) := by
  have input := size_input s
  have low : (x.regs[7].setWidth 32).setWidth 64 = bump s.val := by rw [arg,slot_cast]
  apply Cert.atPc pc
  copy_dst_enter [low,size_address,size.read]
  simp only [slot_nonempty, ↓reduceIte]
  copy_dst_limit [size.read]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
    exact clamp s
  · intro j hj keep
    simp at keep
    obtain ⟨h0,h1,h2⟩ := keep
    simp [Ne.symm h0,Ne.symm h1,Ne.symm h2]

end Kernel.Proofs.Direct.UserImage
