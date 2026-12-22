import Kernel.Proofs.ConsoleRunCall
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem ip20a3e9 : Site 0x20a3e9 (Form.imm32 0xbf 0x40) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a440 : Site 0x20a440 (Form.imm32 0xbf 0x20) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a462 : Site 0x20a462 (Form.imm32 0xbf 0x40) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a3f3 : Site 0x20a3f3 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a3f5 : Site 0x20a3f5 (Form.jcc 4 0x75) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a44a : Site 0x20a44a (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a44c : Site 0x20a44c (Form.jcc 4 0x1e) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

inductive Request : Addr → Addr → Addr → UInt8 → Prop
  | setup : Request 0x20a3e9 0x20a3ee 0x20a3f3 0x40
  | send : Request 0x20a440 0x20a445 0x20a44a 0x20
  | finish : Request 0x20a462 0x20a467 0x20a46c 0x40

inductive Test : Addr → Addr → Prop
  | setup : Test 0x20a3f3 0x20a3f7
  | send : Test 0x20a44a 0x20a44e

variable {x : View} {pc atCall ret next : Addr} {mask : UInt8}

theorem Request.call (h : Request pc atCall ret mask) : Call atCall ret := by
  cases h <;> constructor

theorem request (h : Request pc atCall ret mask) (ip : x.pc = pc) :
    NicExec.GuardCert 1 x (fun y => y.pc = atCall ∧ y.regs[7].setWidth 8 = mask.toBitVec ∧
      KeepsRegs [7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  cases h
  · console_read ip20a3e9
    refine .done ⟨rfl,by simp,?_,rfl⟩
    intro j hj ne
    simp at ne
    simp [Ne.symm ne]
  · console_read ip20a440
    refine .done ⟨rfl,by simp,?_,rfl⟩
    intro j hj ne
    simp at ne
    simp [Ne.symm ne]
  · console_read ip20a462
    refine .done ⟨rfl,by simp,?_,rfl⟩
    intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem testZero (af : Bool) (v : BitVec 32) :
    condHolds 4#4 (testSpec af v v) = (v == 0#32) := by
  change (v &&& v == 0#32) = _
  rw [BitVec.and_self]

theorem branch (h : Test ret next) (ip : x.pc = ret) :
    NicExec.GuardCert 2 x (fun y =>
      y.pc = (if x.regs[0].setWidth 32 = 0 then 0x20a46c else next) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  cases h
  · guard_step ip20a3f3 with [PrepMap.test32]
    console_jcc ip20a3f5 to 0x20a46c else 0x20a3f7
    refine .done ⟨?_,rfl,rfl⟩
    simp [testZero]
  · guard_step ip20a44a with [PrepMap.test32]
    console_jcc ip20a44c to 0x20a46c else 0x20a44e
    refine .done ⟨?_,rfl,rfl⟩
    simp [testZero]

end Kernel.Proofs.Direct.Console.Wait
