import Kernel.Proofs.ConsoleRunFields
import Kernel.Proofs.ConsoleRunPlatform
import Kernel.Proofs.NicExecStart

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a193 : Site 0x20a193 (Form.lea 0x4c 6 (.base 5 (.d32 0xffffff43))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a19a : Site 0x20a19a (ProcessRun.cmpDword (.rip 0x420837) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a1a1 : Site 0x20a1a1 (Form.imm32 0xb9 0x20c3c6) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a1a6 : Site 0x20a1a6 (Form.imm32 0xb8 0x62a9c6) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a1ab : Site 0x20a1ab (Form.cmov64 0x48 4 0xc1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a1af : Site 0x20a1af (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a1b1 : Site 0x20a1b1
    (Form.nop [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

structure Selected (up : Bool) (x y : View) : Prop where
  pc : y.pc = 0x20a1c0
  ptr : y.regs[14] = Tx.atByte 131
  ax : y.regs[0] = if up then 0x62a9c6 else 0x20c3c6
  dx : y.regs[2] = 0
  keep : KeepsRegs [0,1,2,14] x.regs y.regs
  ram : y.ram = x.ram

theorem select {x : View} {up : Bool} (ip : x.pc = 0x20a193) (bp : x.regs[5] = 0x123fe80)
    (flag : memLoad x.ram 0x62a9d8 32 = if up then 1 else 0) :
    NicExec.GuardCert 7 x (Selected up x) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a193 with [bp]
  refine NicExec.GuardCert.cmpRipZero (a := 0x62a9d8) (next := 0x20a1a1) ip20a19a
    (by decide +kernel) (by decide) rfl (by direct_guard []) ?_
  console_read ip20a1a1
  console_read ip20a1a6
  guard_step ip20a1ab with []
  console_read ip20a1af
  console_read ip20a1b1
  refine .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp; rfl
  · simp only [Vector.getElem_set,show (2 : Nat) ≠ 0 by decide,ite_false,ite_true]
    change memLoad x.ram 0x62a9d8#64 32 = _ at flag
    rw [flag]
    cases up <;> rfl
  · simp [Form.xor_self]
  · intro j hj ne
    simp at ne
    simp (disch := omega)

end Kernel.Proofs.Direct.Console.Report
