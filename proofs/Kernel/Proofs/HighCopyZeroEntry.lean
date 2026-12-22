import Kernel.Proofs.ZeroPage
import Kernel.Proofs.BusMemoryHigh

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

def kva (p : Addr) : Addr := 0xffff800000000000 + p

variable {p dst : Addr} {n : Nat}

theorem high (lo : 2^32 ≤ p.toNat) (hi : p.toNat + n ≤ 2^38) :
    BusMemory.High (kva p) p n := by
  refine ⟨lo,hi,?_⟩
  rw [kva, BitVec.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  · simp only [BitVec.reduceToNat]
    omega

theorem slot (i : Fin 16) (lo : (c6iMetalLayout.slotBase i).toNat ≤ p.toNat)
    (hi : p.toNat + n ≤ (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i) :
    BusMemory.High (kva p) p n := by
  have bounds : ∀ j : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase j).toNat ∧
      (c6iMetalLayout.slotBase j).toNat + c6iMetalLayout.slotSize j ≤ 2^38 := by decide
  exact high (Nat.le_trans (bounds i).1 lo) (Nat.le_trans hi (bounds i).2)

theorem pool (lo : c6iMetalLayout.ramfsPool.base.toNat ≤ p.toNat)
    (hi : p.toNat + n ≤ c6iMetalLayout.ramfsPool.base.toNat + c6iMetalLayout.ramfsPool.size) :
    BusMemory.High (kva p) p n :=
  high lo (Nat.le_trans hi (by decide))

theorem kvaddr (h : BusMemory.High dst p n) : kva p = dst := by
  rw [addr_eq, (high h.lo h.hi).offset,h.offset]

theorem high_bits (lo : 2^32 ≤ p.toNat) : p >>> 32 ≠ 0 := by
  intro eq
  have e := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at e
  change p.toNat / 2^32 = 0 at e
  omega

theorem zero_entry_high {x : View} (pc : x.pc = 0x206f40) (arg : x.regs[7] = p)
    (h : BusMemory.High dst p 4096) (stack : Inside Workspace (x.regs[4]-8) 8) :
    Cert 10 x (ZeroPage.Entered x dst) := by
  have choose : (p >>> 32 == 0) = false := beq_eq_false_iff_ne.mpr (high_bits h.lo)
  have addr : 0xffff800000000000#64 + p = dst := kvaddr h
  apply Cert.atPc pc
  zero_entry [arg,choose,addr]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · have form (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
      (Form.test_equal _ _).trans choose
    simp [form]
  · simp [Form.xor_self]
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · exact ⟨_,rfl⟩

theorem cleared_bytes {m : Ram} (h : ZeroPage.initialized p 512 m) :
    Bytes m p.toNat 4096 (fun _ => 0) := by
  intro i hi
  have word := h (i / 8) (by omega) (i % 8) (by omega)
  rw [show p.toNat+i = p.toNat + 8*(i/8) + i%8 by omega, BitVec.ofNat_add,
    BitVec.ofNat_add,BitVec.ofNat_toNat]
  have oct : ∀ j : Fin 8, octet 0 j.val = 0 := by decide
  rw [oct ⟨i%8,by omega⟩] at word
  exact word

end Kernel.Proofs.Direct.HighCopy
