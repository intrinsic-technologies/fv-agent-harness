import Kernel.Proofs.SlotModelTrap
import Kernel.Proofs.SysTransitionForms

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2071f0 : Site 0x2071f0 Form.cld :=
  ⟨Form.cld_ok,
    Form.cld_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2071f1 : Trap.Site 0x2071f1 (Trap.Form.test8 [] (.sib 4 none 0 (.d8 8)) 3) :=
  ⟨Trap.Form.test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Trap.Form.test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2071f6 : Site 0x2071f6 (Form.jcc 5 0x2b) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2071f8 : Trap.Site 0x2071f8 (Trap.Form.push 0x50) :=
  ⟨Trap.Form.push_ok _ (by decide),
    Trap.Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2071f9 : Site 0x2071f9 (Form.signed32 0x48 0xc0 0x207070) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207205 : Site 0x207205 (Form.jcc32 5 0x295) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207211 : Site 0x207211 (Form.jcc32 5 0x289) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207220 : Trap.Site 0x207220 (Trap.Form.pop 0x58) :=
  ⟨Trap.Form.pop_ok _ (by decide),
    Trap.Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207223 : Trap.Site 0x207223 (Trap.Form.push 0x50) :=
  ⟨Trap.Form.push_ok _ (by decide),
    Trap.Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207224 : Trap.Site 0x207224 (Trap.Form.load64 0x48 0 (.sib 4 none 0 (.d8 8))) :=
  ⟨Trap.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Trap.Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207229 : Site 0x207229 (Form.store64 0x48 0 (.abs none 0 0x123ffd8)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207231 : Trap.Site 0x207231 (Trap.Form.load64 0x48 0 (.sib 4 none 0 (.d8 16))) :=
  ⟨Trap.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Trap.Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207236 : Site 0x207236 (Form.store64 0x48 0 (.abs none 0 0x123ffe0)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20723e : Trap.Site 0x20723e (Trap.Form.load64 0x48 0 (.sib 4 none 0 (.d8 24))) :=
  ⟨Trap.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Trap.Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207243 : Site 0x207243 (Form.store64 0x48 0 (.abs none 0 0x123ffe8)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20724b : Trap.Site 0x20724b (Trap.Form.load64 0x48 0 (.sib 4 none 0 (.d8 32))) :=
  ⟨Trap.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Trap.Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207250 : Site 0x207250 (Form.store64 0x48 0 (.abs none 0 0x123fff0)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207258 : Trap.Site 0x207258 (Trap.Form.load64 0x48 0 (.sib 4 none 0 (.d8 40))) :=
  ⟨Trap.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Trap.Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20725d : Site 0x20725d (Form.store64 0x48 0 (.abs none 0 0x123fff8)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207265 : Trap.Site 0x207265 (Trap.Form.pop 0x58) :=
  ⟨Trap.Form.pop_ok _ (by decide),
    Trap.Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207266 : Site 0x207266 (Form.signed32 0x48 0xc4 0x123ffd8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
