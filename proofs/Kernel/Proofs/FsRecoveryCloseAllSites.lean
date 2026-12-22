import Kernel.Proofs.FsRecoveryCloseForms
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2022c0 : Site 0x2022c0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022c1 : Site 0x2022c1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022c4 : Site 0x2022c4 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2022c6 : Site 0x2022c6 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022c7 : Site 0x2022c7 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022ca : Site 0x2022ca (Direct.PrepCert.Form.xor32X 0x45 0xf6) :=
  ⟨SlotModel.PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2022cd : Site 0x2022cd (Form.jmp8 0xa) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022d0 : Site 0x2022d0 (Form.inc64 0x49 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2022d3 : Site 0x2022d3 (Form.compare8 0x49 0xfe 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022d7 : Site 0x2022d7 (Form.jcc 4 0x2a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022d9 : Site 0x2022d9 (Direct.FsRecovery.Form16.read16X 0x42 7 (.sib 3 (some 14) 2 (.d32 0x308))) :=
  ⟨SlotModel.FsRecovery.Form16.read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022e2 : Site 0x2022e2 (storeImm16X 0x42 (.sib 3 (some 14) 2 (.d32 0x308)) 0) :=
  ⟨storeImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    storeImm16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022ed : Site 0x2022ed (Form.storeImm8 0x42 (.sib 3 (some 14) 2 (.d32 0x30a)) 0) :=
  ⟨Form.storeImm8_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022f6 : Site 0x2022f6 (Direct.PrepMap.test32 0xff) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2022f8 : Site 0x2022f8 (Form.jcc 4 0xd6) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022fa : Site 0x2022fa (Direct.RandomRun.dec32 0xcf) :=
  ⟨SlotModel.RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2022fc : Site 0x2022fc (Form.call 0xfffffedf) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202301 : Site 0x202301 (Form.jmp8 0xcd) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202303 : Site 0x202303 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202304 : Site 0x202304 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202306 : Site 0x202306 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202307 : Site 0x202307 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
