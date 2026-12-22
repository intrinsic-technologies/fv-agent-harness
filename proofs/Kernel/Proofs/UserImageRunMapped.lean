import Kernel.Proofs.UserImageRunMappedTail

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat off2M index2M)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound slot_nonempty clamp available size_address size_input)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

structure HugeIndex (s : Fin 16) (i : Nat) (x y : View) : Prop where
  pc : y.pc = 0x2078ee
  slot : y.regs[1] = bump s.val
  index : y.regs[6] = bump i
  regs : KeepsRegs [0,1,2,6,7] x.regs y.regs
  mem : y.ram = x.ram

theorem arena_test (hi : i < 16384) : (cursor2M i >>> 33 == 0#64) = false := by
  apply beq_eq_false_iff_ne.mpr
  rw [Ne,addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,cursor2M_nat (by omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem arena_fits (hi : i < hugePages s) :
    condHolds 3#4 (cmpSpec (bump i) (bump (hugePages s))) = false := by
  change (!decide ((bump i).toNat < (bump (hugePages s)).toNat)) = false
  have bound := hugePages_bound s
  unfold bump
  rw [addr_nat (by omega),addr_nat (by omega)]
  simp [hi]

theorem huge_index (h : MappedCall s ret x) (ip : x.pc = 0x207880)
    (va : x.regs[6] = cursor2M i) (hi : i < hugePages s) : Cert 22 x (HugeIndex s i x) := by
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  have size : memLoad x.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      bump (c6iMetalLayout.slotSize s) := (h.layout.size s).read
  have bound := clamp s
  unfold available at bound
  apply Cert.atPc ip
  slot_step ip207880 with []
  slot_step ip207882 with [va]
  slot_step ip207885 with [va]
  refine Cert.jcc32 ip207889 0x207923 0x20788f (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  have fall (old : StatusFlags) (of af : Bool) :
      condHolds 4#4 (shrSpec old of af 33 (cursor2M i)).2 = false := arena_test lim
  simp only [fall,Bool.false_eq_true,↓reduceIte]
  slot_step ip20788f with []
  slot_step ip207894 with [h.proc,UserMap.sub64,UserMap.sub_value]
  slot_step ip207897 with []
  slot_step ip20789b with [UserMap.imul32Imm32,UserMap.imul_value,UserMap.proc_slot32]
  slot_step ip2078a1 with []
  slot_step ip2078ab with [va,off2M]
  slot_step ip2078ae with [index2M lim]
  slot_step ip2078b2 with [size_address,size]
  · exact size_input s
  slot_step ip2078ba with [size]
  slot_step ip2078bc with [size]
  refine Cert.jcc ip2078c3 0x2078ce 0x2078c5 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [slot_nonempty,↓reduceIte]
  slot_step ip2078ce with []
  slot_step ip2078d5 with []
  slot_step ip2078d9 with []
  slot_step ip2078e0 with []
  slot_step ip2078e5 with [bound]
  slot_step ip2078e9 with [bound]
  refine Cert.jcc ip2078ec 0x207923 0x2078ee (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp [arena_fits hi]
  · simp
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.UserImage
