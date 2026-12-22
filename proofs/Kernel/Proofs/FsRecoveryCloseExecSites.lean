import Kernel.Proofs.FsRecoveryCloseForms
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip202310 : Site 0x202310 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202311 : Site 0x202311 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202314 : Site 0x202314 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202316 : Site 0x202316 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202317 : Site 0x202317 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20231a : Site 0x20231a (Direct.PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20231d : Site 0x20231d (Form.jmp8 0xa) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202320 : Site 0x202320 (Form.inc64 0x49 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202323 : Site 0x202323 (Form.compare8 0x49 0xfe 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202327 : Site 0x202327 (Form.jcc 4 0x35) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202332 : Site 0x202332 (Form.jcc 4 0xec) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20233d : Site 0x20233d (storeImm16X 0x42 (.sib 3 (some 14) 2 (.d32 0x308)) 0) :=
  ⟨storeImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    storeImm16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202348 : Site 0x202348 (Form.storeImm8 0x42 (.sib 3 (some 14) 2 (.d32 0x30a)) 0) :=
  ⟨Form.storeImm8_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202351 : Site 0x202351 (Direct.PrepMap.test32 0xff) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202353 : Site 0x202353 (Form.jcc 4 0xcb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202355 : Site 0x202355 (Direct.RandomRun.dec32 0xcf) :=
  ⟨SlotModel.RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202357 : Site 0x202357 (Form.call 0xfffffe84) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20235c : Site 0x20235c (Form.jmp8 0xc2) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20235e : Site 0x20235e (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20235f : Site 0x20235f (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202361 : Site 0x202361 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202362 : Site 0x202362 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
