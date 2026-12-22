import Kernel.Proofs.NicBarRxTail
import Kernel.Proofs.PrepParamsBranches
import X86Proofs.Refine.Lemma.Store
import Kernel.Proofs.NicBarArithmetic

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {k : Nat} {x : View} {m : Ram}

def tail (m : Ram) (k : Nat) := memLoad m 0x62a9ea#64 16 = BitVec.ofNat 16 k

theorem tailByte (h : tail m k) : memLoad m 0x62a9ea#64 8 = BitVec.ofNat 8 k := by
  have eq := X86Proofs.Refine.extractLsb'_memLoad m 0x62a9ea#64 (n := 16) 0 8
    (by decide) (by decide) (by decide)
  rw [← show (0x62a9ea#64 + BitVec.ofNat 64 (0 / 8)) = 0x62a9ea#64 by rfl,← eq]
  unfold tail at h
  rw [h,← BitVec.setWidth_eq_extractLsb' (by decide),BitVec.setWidth_ofNat_of_le (by decide)]

theorem init (pc : x.pc = 0x20913c) :
    GuardCert 3 x (fun y => y.pc = 0x209149 ∧ y.regs[0] = buffer 0 ∧ y.regs[1] = bump 0 ∧
      y.regs[15] = 0x1607000 ∧ KeepsRegs [0,1,15] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  guard_step ip20913c with []
  guard_step ip209141 with [Form.imm32X]
  guard_step ip209147 with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp <;> rfl
  · simp <;> rfl
  · simp <;> rfl
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem shifted (hk : k < 32) (f : StatusFlags) (of af : Bool) :
    ((shlSpec f of af 4 ((BitVec.ofNat 8 k).setWidth 32)).1.setWidth 64) =
      bump (k*16) := by
  rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  change ((BitVec.ofNat 32 k <<< 4).setWidth 64) = _
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 32 k * BitVec.ofNat 32 16).setWidth 64 = _
  rw [← BitVec.ofNat_mul,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  rfl

theorem index (hk : k < 32) (pc : x.pc = 0x209149) (count : tail x.ram k) :
    GuardCert 2 x (fun y => y.pc = 0x209153 ∧ y.regs[2] = bump (k*16) ∧
      KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  refine loadByte ip209149 0x209150 (by decide +kernel) rfl rfl ?_
  direct_regs [tailByte count]
  guard_step ip209150 with [PrepPci.shl32]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,ite_true]
    exact shifted hk _ _ _
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem phaseBit (hk : k < 32) (af : Bool) :
    condHolds 4#4 (testSpec af ((bump k).setWidth 32) 0x100#32) = true := by
  have bit : ∀ i : Fin 32, (bump i.val).setWidth 32 &&& 0x100#32 = 0 := by decide +kernel
  change (((bump k).setWidth 32 &&& 0x100#32) == 0) = true
  rw [bit ⟨k,hk⟩]
  rfl

theorem flags (hk : k < 32) (pc : x.pc = 0x20917a) (count : tail x.ram k) :
    GuardCert 4 x (fun y => y.pc = 0x20918f ∧ y.regs[6] = bump k ∧ y.regs[7].setWidth 8 = 0x3d ∧
      KeepsRegs [6,7] x.regs y.regs ∧ y.ram = x.ram) := by
  have read : (memLoad x.ram 0x62a9ea#64 16).setWidth 64 = bump k := by
    unfold tail at count
    rw [count,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
    rfl
  apply GuardCert.atPc pc
  refine loadHalf ip20917a 0x209181 (by decide +kernel) rfl rfl ?_
  direct_regs [read]
  guard_step ip209181 with [UserMap.test32Imm32]
  guard_step ip209187 with [PrepCert.Form.setByteX,PrepParams.byteWrite,phaseBit hk]
  guard_step ip20918b with [orByte,PrepParams.byteAlu,PrepParams.low_byte]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp [PrepParams.low_byte] <;> rfl
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem finish (pc : x.pc = 0x2091ae) (count : tail x.ram 32) :
    GuardCert 1 x (fun y => y.pc = 0x2091b5 ∧ y.regs[0] = 32 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  unfold tail at count
  refine loadHalf ip2091ae 0x2091b5 (by decide +kernel) rfl rfl ?_
  direct_regs [count]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp <;> rfl
  · intro j hj keep
    simp at keep
    simp (disch := omega)

end Kernel.Proofs.Direct.NicBar.Rx
