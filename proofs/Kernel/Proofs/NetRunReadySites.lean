import Kernel.Proofs.NetRunPhaseSites

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Ready
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip209490 : Site 0x209490 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209491 : Site 0x209491 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209494 : Site 0x209494 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20949d : Site 0x20949d (Direct.PrepCert.Form.setByte 5 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2094a0 : Site 0x2094a0 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2094a1 : Site 0x2094a1 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip209697 : Site 0x209697 (Form.jcc 4 0x2d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209699 : Site 0x209699 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20969a : Site 0x20969a (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20969d : Site 0x20969d (Direct.FsRecovery.Form16.read16 0 (.rip 0x421344)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2096a4 : Site 0x2096a4 (Direct.PrepCert.Form.extendByte 0xc8) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.extendByte_raw _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096a7 : Site 0x2096a7 (Direct.PrepPci.shl32 0xe1 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096aa : Site 0x2096aa (Direct.PrepPci.testEax 0x100) :=
  ⟨PrepPci.testEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096af : Site 0x2096af (Direct.PrepCert.Form.setByte 4 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096bc : Site 0x2096bc (Direct.PrepCert.Form.setByte 4 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096bf : Site 0x2096bf (Rx.xorBytes 0xc1) :=
  ⟨Rx.xorBytes_ok _ rfl (by decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096c1 : Site 0x2096c1 (Direct.PrepCert.Form.extendByte 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.extendByte_raw _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2096c4 : Site 0x2096c4 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2096c5 : Site 0x2096c5 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2096c6 : Site 0x2096c6 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2096c8 : Site 0x2096c8 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Ready
