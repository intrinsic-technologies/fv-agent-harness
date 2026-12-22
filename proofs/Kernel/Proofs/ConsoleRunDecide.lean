import Kernel.Proofs.ConsoleRunGuard
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.Console.Decide
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem ip20a4a7 : Site 0x20a4a7 (PrepCert.Form.andBytesX 0x41 0xf9) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.andBytesX_raw 0x41 0xf9 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a4aa : Site 0x20a4aa (PrepMap.cmov32 5 0xc6) :=
  ⟨PrepMap.cmov32_ok _ _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a4ad : Site 0x20a4ad (PrepCert.Form.cmpByteX 0x41 0xfa 0xff) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.cmpByteX_raw 0x41 0xfa 0xff (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a4b1 : Site 0x20a4b1 (PrepMap.cmov32X 0x41 4 0xc0) :=
  ⟨PrepMap.cmov32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a4b5 : Site 0x20a4b5 (Form.jcc 4 0x0b) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a4b7 : Site 0x20a4b7 (PrepCert.Form.testBytesX 0x45 0xc9) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw 0x45 0xc9 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a4ba : Site 0x20a4ba (Form.jcc 5 6) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem andByte (af : Bool) (x y : BitVec 8) :
    (andSpec af x y).1 = x &&& y := rfl

theorem andBranch (af : Bool) (x y : BitVec 8) :
    condHolds 5#4 (andSpec af x y).2 = !(x &&& y == 0#8) := rfl

theorem cmpBranch (x y : BitVec 8) :
    condHolds 4#4 (cmpSpec x y) = (x == y) := PrepParams.cmp_je _ _

theorem testBranch (af : Bool) (x : BitVec 8) :
    condHolds 5#4 (testSpec af x x) = !(x == 0#8) := by
  change (!(x &&& x == 0#8)) = _
  rw [BitVec.and_self]

variable {x y : View} {status mask : BitVec 8}

structure Masked (status mask : BitVec 8) (x y : View) : Prop where
  pc : y.pc = 0x20a4ad
  masked : y.regs[9].setWidth 8 = status &&& mask
  hit : status &&& mask ≠ 0 → y.regs[0] = 1
  keep : KeepsRegs [0,9] x.regs y.regs
  ram : y.ram = x.ram

theorem select (ip : x.pc = 0x20a4a7) (sample : x.regs[9].setWidth 8 = status)
    (arg : x.regs[7].setWidth 8 = mask) (one : x.regs[6] = 1) :
    NicExec.GuardCert 2 x (Masked status mask x) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a4a7 with [PrepCert.Form.andBytesX,PrepParams.byteAlu,sample,arg,andByte]
  guard_step ip20a4aa with [PrepMap.cmov32]
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp [PrepParams.low_byte]
  · intro hit
    change status &&& mask ≠ 0#8 at hit
    simp [andBranch,hit,one]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

structure Classified (status : BitVec 8) (x y : View) : Prop where
  pc : y.pc = if status = 0xff then 0x20a4c2 else 0x20a4b7
  missing : status = 0xff → y.regs[0] = 0
  hit : status ≠ 0xff → x.regs[0] = 1 → y.regs[0] = 1
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem classify (ip : x.pc = 0x20a4ad) (sample : x.regs[10].setWidth 8 = status)
    (zero : x.regs[8] = 0) : NicExec.GuardCert 3 x (Classified status x) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a4ad with [PrepCert.Form.cmpByteX,sample]
  guard_step ip20a4b1 with [PrepMap.cmov32X]
  console_jcc ip20a4b5 to 0x20a4c2 else 0x20a4b7
  refine .done ⟨?_,?_,?_,?_,rfl⟩
  · simp [cmpBranch]
  · intro absent
    simp [cmpBranch,absent,zero]
  · intro present one
    change status ≠ 255#8 at present
    simp [cmpBranch,present,one]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem dispatch (ip : x.pc = 0x20a4b7) (bits : x.regs[9].setWidth 8 = mask) :
    NicExec.GuardCert 2 x (fun y => y.pc = (if mask = 0 then 0x20a4bc else 0x20a4c2) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a4b7 with [PrepCert.Form.testBytesX,bits]
  console_jcc ip20a4ba to 0x20a4c2 else 0x20a4bc
  refine .done ⟨?_,rfl,rfl⟩
  by_cases z : mask = 0#8 <;> simp [testBranch,z]

end Kernel.Proofs.Direct.Console.Decide
