import Kernel.Proofs.ConsoleRunDecide
import Kernel.Proofs.PrepMapExtra

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a162 : Site 0x20a162 (PrepMap.and32Imm8 0xe0 15) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a165 : Site 0x20a165 (PrepMap.lea32 1 (.base 0 (.d8 0x57))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a168 : Site 0x20a168 (PrepMap.lea32 2 (.base 0 (.d8 0x30))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a16b : Site 0x20a16b (Form.cmp32 0xf8 10) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a16e : Site 0x20a16e (PrepCert.Form.extendByte 0xc2) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.extendByte_raw 0xc2 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a171 : Site 0x20a171 (PrepCert.Form.extendByte 0xc9) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.extendByte_raw 0xc9 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a174 : Site 0x20a174 (PrepMap.cmov32 2 0xc8) :=
  ⟨PrepMap.cmov32_ok _ _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

def hvDigit (hv : Bool) : UInt8 := if hv then 0x31 else 0x30

theorem masked (af : Bool) (x y : BitVec 32) :
    (andSpec af x y).1 = x &&& y := rfl

theorem digit {hv : Bool} {x : View} (ip : x.pc = 0x20a162)
    (ax : x.regs[0] = if hv then 1 else 0) :
    NicExec.GuardCert 7 x (fun y => y.pc = 0x20a177 ∧
      y.regs[1].setWidth 8 = (hvDigit hv).toBitVec ∧
      KeepsRegs [0,1,2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a162 with [PrepMap.and32Imm8,masked,ax]
  guard_step ip20a165 with [PrepMap.lea32,leaSpec]
  guard_step ip20a168 with [PrepMap.lea32,leaSpec]
  guard_step ip20a16b with []
  guard_step ip20a16e with [PrepCert.Form.extendByte,PrepParams.byteWrite]
  guard_step ip20a171 with [PrepCert.Form.extendByte,PrepParams.byteWrite]
  guard_step ip20a174 with [PrepMap.cmov32,PrepParams.cmp_jb]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · rw [Vector.getElem_set_self]
    cases hv <;> rfl
  · intro j hj ne
    simp at ne
    simp (disch := omega)

end Kernel.Proofs.Direct.Console.Report
