import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsBlocks

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem limitValue {len : Nat} (hi : len ≤ 0x800000) :
    (if condHolds 2#4 (cmpSpec (bump len) 0x800000#64) then bump len else 0x800000#64) =
      bump len := by
  have lt : condHolds 2#4 (cmpSpec (bump len) 0x800000#64) =
      decide ((bump len).toNat < 0x800000) := rfl
  rw [lt,show (bump len).toNat = len from addr_nat (by omega)]
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · simp [h]
  · rfl

private theorem zeroBranch {len : Nat} (hi : len ≤ 0x800000) (af : Bool) :
    (if condHolds 4 (testSpec af (bump len) (bump len)) then 0x203b41#64 else 0x203af0) =
      if len = 0 then 0x203b41#64 else 0x203af0 := by
  have eq : bump len = 0 ↔ len = 0 := by
    rw [addr_eq,show (bump len).toNat = len from addr_nat (by omega)]
    rfl
  simp only [Form.test_equal,beq_iff_eq,eq]

theorem sizeLimit {x : View} {len : Nat} (pc : x.pc = 0x203ad7)
    (bp : x.regs[5] = 0x123ffd0) (saved : memLoad x.ram 0x123ff98 64 = bump len)
    (hi : len ≤ 0x800000) :
    GuardCert 6 x (fun y => y.pc = (if len = 0 then 0x203b41 else 0x203af0) ∧
      y.regs[0] = bump len ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have cell : memLoad x.ram 0x123ff98#64 64 = bump len := saved
  apply GuardCert.atPc pc
  journal_rf_limit [bp,cell]
  apply GuardCert.done
  refine ⟨?_,?_,?_,rfl⟩
  · exact zeroBranch hi _
  · simp only [Vector.getElem_set_self]
    exact limitValue hi
  · intro j hj keep
    simp at keep
    simp (disch := omega)

private theorem rounded {len : Nat} (hi : len ≤ 0x800000) :
    (bump len + 0xfff#64) >>> 12 = bump ((len+4095)/4096) := by
  rw [show bump len + 0xfff#64 = bump (len+4095) from bump_add len 4095]
  apply BitVec.eq_of_toNat_eq
  unfold bump
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,addr_nat (by omega),addr_nat (by omega)]

theorem setupBlocks {x : View} {len : Nat} (pc : x.pc = 0x203af0)
    (ax : x.regs[0] = bump len) (si : x.regs[6] = 2) (hi : len ≤ 0x800000) :
    GuardCert 5 x (fun y => y.pc = 0x203b10 ∧ y.regs[1] = 0 ∧
      y.regs[2] = bump ((len+4095)/4096) ∧ y.regs[6] = 0x40d0 ∧
      KeepsRegs [1,2,6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  journal_rf_blocks_start [ax,si,rounded hi]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [Form.xor_self]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem setLength {x : View} {len : Nat} (pc : x.pc = 0x203b3a)
    (ax : x.regs[0] = bump len) (off : x.regs[6] = 0x40d0) :
    GuardCert 1 x (fun y => y.pc = 0x203b41 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x226bb8 (bump len)) := by
  apply GuardCert.atPc pc
  journal_rf_length [off]
  apply GuardCert.done
  exact ⟨rfl,rfl,by simp [ax,off]⟩

end Kernel.Proofs.Direct.Ramfs
