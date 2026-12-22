import Kernel.Proofs.ConsoleRunGuard
import Kernel.Proofs.RandomRunDec
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Console.Decide
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem ip20a4bc : Site 0x20a4bc (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a4be : Site 0x20a4be (Form.jcc 5 0xe0) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a4c0 : Site 0x20a4c0 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

variable {x : View} {n : Nat}

theorem prior (n : Nat) :
    (bump (n+1)).setWidth 32 - 1#32 = BitVec.ofNat 32 n := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide),BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem retry_pc (f : StatusFlags) (bound : n < 200000) :
    (if condHolds 5#4 (decSpec f ((bump (n+1)).setWidth 32)).2 then 0x20a4a0#64
      else 0x20a4c0#64) = if n = 0 then 0x20a4c0#64 else 0x20a4a0#64 := by
  have eq : BitVec.ofNat 32 n = 0#32 ↔ n = 0 := by
    constructor
    · intro h
      have val := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
      exact val
    · rintro rfl; rfl
  rw [RandomRun.dec_ne]
  have pred : (bump (n+1)).setWidth 32 - 1 = BitVec.ofNat 32 n := prior n
  rw [pred]
  by_cases z : n = 0
  · simp [z]
  · simp [z,mt eq.mp z]

structure Counted (n : Nat) (x y : View) : Prop where
  pc : y.pc = if n = 0 then 0x20a4c0 else 0x20a4a0
  count : y.regs[1] = bump n
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

theorem retry (ip : x.pc = 0x20a4bc) (count : x.regs[1] = bump (n+1))
    (bound : n < 200000) : NicExec.GuardCert 2 x (Counted n x) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a4bc with [RandomRun.dec32,RandomRun.dec_value]
  console_jcc ip20a4be to 0x20a4a0 else 0x20a4c0
  refine .done ⟨?_,?_,?_,rfl⟩
  · rw [count]
    exact retry_pc _ bound
  · simp only [Vector.getElem_set_self,count,prior]
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem timeout (ip : x.pc = 0x20a4c0) :
    NicExec.GuardCert 1 x (fun y => y.pc = 0x20a4c2 ∧ y.regs[0] = 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  console_read ip20a4c0
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp [Form.xor_self]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.Console.Decide
