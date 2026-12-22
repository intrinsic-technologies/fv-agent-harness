import Kernel.Proofs.FamilyVmRenameSites
import Kernel.Proofs.FamilyPathsRemoveChildSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip204900 : Site 0x204900 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204901 : Site 0x204901 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204904 : Site 0x204904 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204906 : Site 0x204906 (Form.imm32 0xba 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20490b : Site 0x20490b (Form.imm32 0xb8 0x224b64) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204910 : Site 0x204910 (Form.jmp8 0x2e) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204920 : Site 0x204920 (Form.cmpImm32 0x48 0xfa 0xff) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204927 : Site 0x204927 (Form.lea 0x48 6 (.base 2 (.d8 1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20492b : Site 0x20492b (Direct.PrepCert.Form.setByte 2 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20492e : Site 0x20492e (Direct.UserCopy.Leaf.addRax 0x48 0x2068) :=
  ⟨UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204934 : Site 0x204934 (Form.move 0x48 0xf2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204937 : Site 0x204937 (Form.cmpImm32 0x48 0xfe 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20493e : Site 0x20493e (Form.jcc 4 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204940 : Site 0x204940 (Form.cmpMem8 0x48 (.base 0 (.d8 0xe4)) 0) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204945 : Site 0x204945 (Form.jcc 4 0xd9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204947 : Site 0x204947 (Form.cmpMem32Imm8 (.base 0 .none) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20494a : Site 0x20494a (Form.jcc 4 0xd4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20494c : Site 0x20494c (Form.cmpMem32Reg 7 (.base 0 (.d8 0xfc))) :=
  ⟨Form.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Reg_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20494f : Site 0x20494f (Form.jcc 5 0xcf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204951 : Site 0x204951 (Direct.PrepCert.Form.extendByte 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.extendByte_raw _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204954 : Site 0x204954 (Form.imm83 .band .legacy 0xe0 1) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204957 : Site 0x204957 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204958 : Site 0x204958 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child
