import Kernel.Proofs.ConsoleRunTx
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.Console.Tx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem ip20a3f7 : Site 0x20a3f7 (Form.imm32X 0x41 0xbd 0xea600003) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a3fd : Site 0x20a3fd (Form.lea 0x4b 0 (.sib 14 (some 12) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a401 : Site 0x20a401 (Form.add8 0x48 0xc0 16) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a42d : Site 0x20a42d (Form.cmp64 0x48 0xc3) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a430 : Site 0x20a430 (Form.jcc 3 0x30) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a432 : Site 0x20a432 (UserMap.sub64 0x4d 0xfc) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a435 : Site 0x20a435 (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a437 : Site 0x20a437 (Form.nop [0x66] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

structure Lengths (n : Nat) (rs : Regs) : Prop where
  start : rs[3] = 0x123fd40
  stop : rs[14] + rs[12] + 16 = atByte n
  diff : rs[12] - rs[15] = bump n

structure Armed (n : Nat) (rs : Regs) : Prop where
  start : rs[3] = 0x123fd40
  stop : rs[0] = atByte n
  diff : rs[12] - rs[15] = bump n
  port : rs[13] = 0xea600003

variable {x : View} {n : Nat}

theorem arm (pc : x.pc = 0x20a3f7) (len : Lengths n x.regs) :
    NicExec.GuardCert 3 x (fun y => y.pc = 0x20a405 ∧ Armed n y.regs ∧
      KeepsRegs [0,13] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a3f7 with [Form.imm32X]
  guard_step ip20a3fd with []
  console_read ip20a401
  refine .done ⟨rfl,⟨?_,?_,?_,?_⟩,?_,rfl⟩
  · simpa using len.start
  · simpa [Form.add_value] using len.stop
  · simpa using len.diff
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem nonempty (lo : 0 < n) (hi : n ≤ 280) :
    (if condHolds 3#4 (cmpSpec 0x123fd40#64 (atByte n)) then 0x20a462#64 else 0x20a432#64)
      = 0x20a432#64 := by
  have cc : condHolds 3#4 (cmpSpec 0x123fd40#64 (atByte n)) =
      decide ((atByte n).toNat ≤ (0x123fd40#64).toNat) := PrepParams.cmp_jae _ _
  rw [cc,atByte,bump,addr_sum _ _ (by simp; omega)]
  simp [lo]

theorem beginStream (pc : x.pc = 0x20a42d) (h : Armed n x.regs) (lo : 0 < n) (hi : n ≤ 280) :
    NicExec.GuardCert 5 x (fun y => y.pc = 0x20a440 ∧ y.regs[3] = bump 0 ∧
      y.regs[12] = bump n ∧ KeepsRegs [3,12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a42d with [Form.cmp64,h.start,h.stop]
  console_jcc ip20a430 to 0x20a462 else 0x20a432
  rw [nonempty lo hi]
  guard_step ip20a432 with [UserMap.sub64,UserMap.sub_value]
  console_read ip20a435
  console_read ip20a437
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp [Form.xor_self,bump]
  · simp [h.diff]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

end Kernel.Proofs.Direct.Console.Tx
