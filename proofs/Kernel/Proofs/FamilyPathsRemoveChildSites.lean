import Kernel.Proofs.FamilyPathsRemoveModeSites
import Kernel.Proofs.UserCopyRunSlotBulk
import Kernel.Proofs.FamilyPathsMkdirSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20487c : Site 0x20487c (PrepCert.Form.immByte 0xb2 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb2 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20487e : Site 0x20487e (Form.imm32 0xbe 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204883 : Site 0x204883 (Form.imm32 0xb8 0x224b64) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204888 : Site 0x204888 (Form.jmp8 0x26) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204890 : Site 0x204890 (Form.cmpImm32 0x48 0xfe 0xff) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204897 : Site 0x204897 (Form.lea 0x4c 0 (.base 6 (.d8 1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20489b : Site 0x20489b (Direct.PrepCert.Form.setByte 2 0xc2) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20489e : Site 0x20489e (Direct.UserCopy.Leaf.addRax 0x48 0x2068) :=
  ⟨UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2048a4 : Site 0x2048a4 (Form.move 0x4c 0xc6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048a7 : Site 0x2048a7 (Form.cmpImm32 0x49 0xf8 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2048ae : Site 0x2048ae (Form.jcc 4 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048b0 : Site 0x2048b0 (Form.cmpMem8 0x48 (.base 0 (.d8 0xe4)) 0) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048b5 : Site 0x2048b5 (Form.jcc 4 0xd9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048b7 : Site 0x2048b7 (Form.cmpMem32Imm8 (.base 0 .none) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048ba : Site 0x2048ba (Form.jcc 4 0xd4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048bc : Site 0x2048bc (Form.cmpMem32Reg 7 (.base 0 (.d8 0xfc))) :=
  ⟨Form.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Reg_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048bf : Site 0x2048bf (Form.jcc 5 0xcf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048c1 : Site 0x2048c1 (Form.signed32 0x48 0xc0 0xffffffd9) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2048c8 : Site 0x2048c8 (Form.testF6 .legacy 0xc2 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048cb : Site 0x2048cb (Form.jcc32 5 0xffffff1e) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048d1 : Site 0x2048d1 (Form.storeImm 0x48 (.base 1 (.d32 0x222af8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048dc : Site 0x2048dc (Form.call 0xffffe9ff) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048e1 : Site 0x2048e1 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2048e3 : Site 0x2048e3 (Form.jmp32 0xffffff07) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
