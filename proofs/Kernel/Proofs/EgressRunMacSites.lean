import Kernel.Proofs.PrepCopyExtra
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule Form.dec64_ok

namespace EgressRun.Filter

theorem ip206538 : Site 0x206538 (Form.jcc32 5 0x1aa) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20653e : Site 0x20653e (Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206545 : Site 0x206545 (Form.nop [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206550 : Site 0x206550 (Form.compare8 0x48 0xf8 4) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206554 : Site 0x206554 (Form.jcc 4 0x1e) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20655c : Site 0x20655c (Form.lea 0x48 1 (.base 0 (.d8 1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206565 : Site 0x206565 (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206568 : Site 0x206568 (Form.jcc 4 0xe6) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20656a : Site 0x20656a (Form.compare8 0x48 0xf9 5) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20656e : Site 0x20656e (Form.jcc32 2 0x174) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20657b : Site 0x20657b (Form.jcc32 5 0x167) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206581 : Site 0x206581 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip206583 : Site 0x206583 (Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206590 : Site 0x206590 (Form.compare8 0x48 0xf8 5) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206594 : Site 0x206594 (Form.jcc 4 0x21) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20659c : Site 0x20659c (Form.lea 0x48 1 (.base 0 (.d8 1))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2065a5 : Site 0x2065a5 (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2065a8 : Site 0x2065a8 (Form.jcc 4 0xe6) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2065aa : Site 0x2065aa (Direct.Form.dec64 0x48 0xc9) :=
  ⟨Form.dec64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Direct.Form.dec64_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2065ad : Site 0x2065ad (Form.compare8 0x48 0xf9 5) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2065b1 : Site 0x2065b1 (Form.jcc32 2 0x131) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

end EgressRun.Filter
end Kernel.Proofs.Direct.SlotModel
