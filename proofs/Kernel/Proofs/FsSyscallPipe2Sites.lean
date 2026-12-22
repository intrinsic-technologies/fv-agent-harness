import Kernel.Proofs.ImmediateFamilyExtra
import Kernel.Proofs.ColdGuardSlotFcntlWord
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.UserAllocRunSlotCount

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false

theorem testF7Pipe2_ok (r m : UInt8) (v : BitVec 32) (hr : (ImmMode.wide r).Valid)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (testF7 (.wide r) m v) := by
  refine flagOp_ok ?_
  intro _ s h code low
  have step := IRQ.Library.X86Proofs.test_r64_imm32_step s h r m v hr hm hu code low
  simp only [Operand.read_reg64] at step
  exact step

end Kernel.Proofs.Direct.Form

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
slot_rule Form.testF7Pipe2_ok
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip202cc0 : Site 0x202cc0 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202cc7 : Site 0x202cc7 (Form.testF7 (.wide 0x48) 0xc2 0xfff7ffff) :=
  ⟨Form.testF7Pipe2_ok _ _ _ (by decide) (by decide) (by decide), Form.testF7_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cce : Site 0x202cce (Form.jcc 4 1) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cd0 : Site 0x202cd0 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip202cd1 : Site 0x202cd1 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cd2 : Site 0x202cd2 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cd5 : Site 0x202cd5 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202cd7 : Site 0x202cd7 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202cd9 : Site 0x202cd9 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202cdb : Site 0x202cdb (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202cdd : Site 0x202cdd (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cde : Site 0x202cde (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202ce2 : Site 0x202ce2 (Form.move 0x49 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ce5 : Site 0x202ce5 (Form.move 0x48 0xf3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ce8 : Site 0x202ce8 (Form.move 0x49 0xfe) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ceb : Site 0x202ceb (Form.imm32 0xba 8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cf0 : Site 0x202cf0 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cf5 : Site 0x202cf5 (Form.call 0x2b96) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cfa : Site 0x202cfa (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202cfd : Site 0x202cfd (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d04 : Site 0x202d04 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d07 : Site 0x202d07 (Form.jcc 4 0xf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d09 : Site 0x202d09 (Form.add8 0x48 0xc4 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d18 : Site 0x202d18 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d1a : Site 0x202d1a (Form.nop [0x66] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d3c : Site 0x202d3c (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d3f : Site 0x202d3f (Form.jcc 8 0xc8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d41 : Site 0x202d41 (Direct.PrepMap.lea32 1 (.base 0 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d44 : Site 0x202d44 (Form.signed32 0x49 0xc4 0xffffffe8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d4b : Site 0x202d4b (Form.cmp32 0xf9 0x1f) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d4e : Site 0x202d4e (Form.jcc 7 0x29) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d50 : Site 0x202d50 (Form.move32 0xc9) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d52 : Site 0x202d52 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d79 : Site 0x202d79 (Form.test64 0x4d 0xe4) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d7c : Site 0x202d7c (Form.jcc 8 0x6a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d7e : Site 0x202d7e (Form.move 0x49 0xc5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d81 : Site 0x202d81 (Form.lea 0x48 7 (.base 5 (.d8 0xd0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d85 : Site 0x202d85 (Form.lea 0x48 6 (.base 5 (.d8 0xd4))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d89 : Site 0x202d89 (Form.call 0xfffff632) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d8e : Site 0x202d8e (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d91 : Site 0x202d91 (Form.jcc32 5 0xffffff72) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d97 : Site 0x202d97 (Direct.UserAlloc.shr32X 0x41 0xef 0x13) :=
  ⟨SlotModel.UserAlloc.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202d9b : Site 0x202d9b (Form.load32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202d9e : Site 0x202d9e (Form.inc32 0xc0) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202da0 : Site 0x202da0 (FsRun.Fcntl.store16X 0x43 0 (.sib 14 (some 13) 2 (.d32 0x308))) :=
  ⟨FsRun.Fcntl.store16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, FsRun.Fcntl.store16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202da9 : Site 0x202da9 (Form.store8X 0x47 7 (.sib 14 (some 13) 2 (.d32 0x30a))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202db1 : Site 0x202db1 (Form.load32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202db4 : Site 0x202db4 (Form.inc32 0xc0) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202db6 : Site 0x202db6 (FsRun.Fcntl.store16X 0x43 0 (.sib 14 (some 12) 2 (.d32 0x308))) :=
  ⟨FsRun.Fcntl.store16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, FsRun.Fcntl.store16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202dbf : Site 0x202dbf (Form.store8X 0x47 7 (.sib 14 (some 12) 2 (.d32 0x30a))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202dc7 : Site 0x202dc7 (Form.store32X 0x44 5 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202dcb : Site 0x202dcb (Form.store32X 0x44 4 (.base 5 (.d8 0xcc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202dcf : Site 0x202dcf (Form.lea 0x48 2 (.base 5 (.d8 0xc8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202dd3 : Site 0x202dd3 (Form.imm32 0xb9 8) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202dd8 : Site 0x202dd8 (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ddb : Site 0x202ddb (Form.move 0x48 0xde) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202dde : Site 0x202dde (Form.call 0x2dad) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202de3 : Site 0x202de3 (Form.jmp32 0xffffff21) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202de8 : Site 0x202de8 (Form.move 0x4c 0xe0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202deb : Site 0x202deb (Form.jmp32 0xffffff19) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
