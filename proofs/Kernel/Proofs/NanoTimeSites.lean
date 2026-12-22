import Kernel.Proofs.NanoTimeArithmetic
import Kernel.Proofs.NanoTimeLoad
import Kernel.Proofs.ClockSites
import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.NanoTime
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip206d60 : Site 0x206d60 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d61 : Site 0x206d61 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip206d64 : Site 0x206d64 (Form.call 0x787) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d69 : Site 0x206d69 (Form.subLoad64 0x48 0 (.rip 0x422bf8)) :=
  ⟨Form.subLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.subLoad64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d70 : Site 0x206d70 (Form.load64 0x48 1 (.rip 0x6489)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d77 : Site 0x206d77 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d79 : Site 0x206d79 (Form.div64 0x48 0xf1) :=
  ⟨Form.div64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.div64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip206d7c : Site 0x206d7c (Form.imul64Imm32 0x48 0xf0 1000) :=
  ⟨Form.imul64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.imul64Imm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d83 : Site 0x206d83 (Form.imul64Imm32 0x48 0xc2 1000) :=
  ⟨Form.imul64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.imul64Imm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d8a : Site 0x206d8a (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d8c : Site 0x206d8c (Form.div64 0x48 0xf1) :=
  ⟨Form.div64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.div64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip206d8f : Site 0x206d8f (Form.add64 0x48 0xf0) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206d92 : Site 0x206d92 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206d93 : Site 0x206d93 Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip206dcc : Site 0x206dcc (Form.subLoad64 0x48 0 (.rip 0x422b95)) :=
  ⟨Form.subLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.subLoad64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206dd3 : Site 0x206dd3 (Form.load64 0x48 1 (.rip 0x6426)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206dda : Site 0x206dda (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ddc : Site 0x206ddc (Form.div64 0x48 0xf1) :=
  ⟨Form.div64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.div64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip206ddf : Site 0x206ddf (Form.imul64Imm32 0x48 0xf0 1000) :=
  ⟨Form.imul64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.imul64Imm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206de6 : Site 0x206de6 (Form.imul64Imm32 0x48 0xc2 1000) :=
  ⟨Form.imul64Imm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.imul64Imm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206ded : Site 0x206ded (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206def : Site 0x206def (Form.div64 0x48 0xf1) :=
  ⟨Form.div64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.div64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.NanoTime
