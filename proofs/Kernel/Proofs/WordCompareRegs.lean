import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.SlotModel
import Kernel.Proofs.KernelTables.RuntimeFdTables

namespace Kernel.Proofs.Direct.WordCompare
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def regImm8 (m : UInt8) (v : BitVec 8) : Form :=
  Form.flagOp (0x66 :: 0x83 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 16) (v.signExtend 16)

theorem regImm8_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (regImm8 m v) := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.cmp_r16_imm8_step s h m v hm hu hc lo

theorem regImm8_local (m v) : Local (regImm8 m v) :=
  Form.local_of_mem fun _ _ _ g => ⟨g,fun _ => rfl⟩

theorem ip2020ff : Site 0x2020ff (regImm8 0xfe 0x80) :=
  ⟨regImm8_ok _ _ rfl rfl,regImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202adb : Site 0x202adb (regImm8 0xf8 0x80) :=
  ⟨regImm8_ok _ _ rfl rfl,regImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202b4b : Site 0x202b4b (regImm8 0xff 0x80) :=
  ⟨regImm8_ok _ _ rfl rfl,regImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202e0b : Site 0x202e0b (regImm8 0xf8 0x80) :=
  ⟨regImm8_ok _ _ rfl rfl,regImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202edc : Site 0x202edc (regImm8 0xf8 0x80) :=
  ⟨regImm8_ok _ _ rfl rfl,regImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2087f4 : Site 0x2087f4 (regImm8 0xf9 0x80) :=
  ⟨regImm8_ok _ _ rfl rfl,regImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202103 : Site 0x202103 (Form.jcc 2 0x13) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem lookup {x : View} (ip : x.pc = 0x2020ff) (n : BitVec 16)
    (index : x.regs[6].setWidth 16 = ((n.setWidth 64 - 129).setWidth 32).setWidth 16) :
    Cert 2 x (fun y =>
      y.pc = (if 0 < n.toNat ∧ n.toNat ≤ 128 then 0x202105 else 0x202118) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine .issue ip2020ff ip trivial fun _ => ?_
  change Cert 1 {x with pc := x.pc + 4, flags :=
    (cmpSpec (x.regs[6].setWidth 16) 0xff80).store x.flags} _
  rw [ip,index]
  refine Cert.jcc ip202103 0x202118 0x202105 (by decide +kernel) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,condHolds_2,Kernel.Proofs.KernelObjects.FdPipe.lookup_guard]
  by_cases h : 0 < n.toNat ∧ n.toNat ≤ 128 <;> simp [h]

end Kernel.Proofs.Direct.WordCompare

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
slot_rule WordCompare.regImm8_ok
slot_rule WordCompare.ip2020ff
slot_rule WordCompare.ip202adb
slot_rule WordCompare.ip202b4b
slot_rule WordCompare.ip202e0b
slot_rule WordCompare.ip202edc
slot_rule WordCompare.ip2087f4
slot_rule WordCompare.ip202103
slot_rule WordCompare.lookup

end Kernel.Proofs.Direct.SlotModel
