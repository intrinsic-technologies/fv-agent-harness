import Kernel.Proofs.Registers
import X86Proofs.Instructions.Adc.Generated.Imm8.Step

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.adc_r32_imm8_step

def adc32 (m : UInt8) (v : BitVec 8) : Form :=
  Form.alu (0x83 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    adcSpec (StatusFlags.ofRFLAGS x.flags).CF
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem adc32_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 2) : Verified (adc32 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.adc_r32_imm8_step s h m v hm hu hc lo

theorem ip2023d7 : Site 0x2023d7 (adc32 0xd1 0) :=
  ⟨adc32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem adc_value (refs : BitVec 32) (n : Nat) (hn : n ≤ 128) :
    (adcSpec (cmpSpec refs 1).CF ((BitVec.ofNat 64 n).setWidth 32) 0).1.setWidth 64 =
      BitVec.ofNat 64 (n + if refs = 0 then 1 else 0) := by
  have cf : (cmpSpec refs 1).CF = decide (refs = 0) := by
    change decide (refs.toNat < 1) = _
    rw [decide_eq_decide]
    constructor
    · intro low
      apply BitVec.eq_of_toNat_eq
      change refs.toNat = 0
      omega
    · rintro rfl
      decide
  rw [cf]
  apply BitVec.eq_of_toNat_eq
  change ((((BitVec.ofNat 64 n).setWidth 32 + 0#32 +
    BitVec.ofNat 32 (decide (refs = 0)).toNat).setWidth 64).toNat) = _
  rw [BitVec.add_zero, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases zero : refs = 0
  · rw [decide_eq_true zero, ite_eq_left zero, Bool.toNat_true]
    omega
  · rw [decide_eq_false zero, ite_eq_right zero, Bool.toNat_false]
    omega

theorem count_step {x : View} (pc : x.pc = 0x2023d7) {n : Nat} (hn : n ≤ 128)
    (rcx : x.regs[1] = BitVec.ofNat 64 n) {refs : BitVec 32}
    (cmp : StatusFlags.ofRFLAGS x.flags = cmpSpec refs 1) :
    Cert 1 x (fun y => y.pc = 0x2023da ∧
      y.regs = x.put 1 (BitVec.ofNat 64 (n + if refs = 0 then 1 else 0)) ∧ y.ram = x.ram) := by
  refine .issue ip2023d7 pc trivial fun _ => .done ⟨?_,?_,rfl⟩
  · change x.pc + 3 = 0x2023da
    rw [pc]
    rfl
  · change x.put 1 ((adcSpec (StatusFlags.ofRFLAGS x.flags).CF (x.regs[1].setWidth 32) 0).1.setWidth 64) = _
    rw [cmp,rcx,adc_value refs n hn]

end Kernel.Proofs.Direct.FsRun
