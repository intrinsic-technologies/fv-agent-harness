import Kernel.Proofs.NicAdminLoad

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem ip208d54 : LoadSite 0x208d54 (load32 0 (.abs none 0 0x1600004)) :=
  ⟨load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209ce3 : LoadSite 0x209ce3 (load32 1 (.abs none 0 0x1600004)) :=
  ⟨load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209e50 : LoadSite 0x209e50 (read8X 0x41 0 (.sib 12 none 0 .none)) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209e8c : LoadSite 0x209e8c (load64 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1000))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209e94 : LoadSite 0x209e94 (load64 0x48 2 (.sib 7 (some 0) 0 (.d32 0x1008))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209ea3 : LoadSite 0x209ea3 (load64 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1038))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209eaf : LoadSite 0x209eaf (load64 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1030))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209ebb : LoadSite 0x209ebb (load64 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1028))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209ec7 : LoadSite 0x209ec7 (load64 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1020))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209ed3 : LoadSite 0x209ed3 (load64 0x48 1 (.sib 7 (some 0) 0 (.d32 0x1018))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209edf : LoadSite 0x209edf (load64 0x48 0 (.sib 7 (some 0) 0 (.d32 0x1010))) :=
  ⟨load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip2091f3 : LoadSite 0x2091f3 (read8X 0x45 0 (.sib 15 (some 2) 0 (.d8 4))) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip20933b : LoadSite 0x20933b (read8X 0x45 0 (.sib 15 (some 2) 0 (.d8 4))) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209256 : LoadSite 0x209256 (load32X 0x41 2 (.sib 15 (some 7) 0 (.d8 0x10))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip20939e : LoadSite 0x20939e (load32X 0x41 2 (.sib 15 (some 7) 0 (.d8 0x10))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip2093f0 : LoadSite 0x2093f0 (read8X 0x41 1 (.sib 15 (some 1) 0 (.d8 4))) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

end Kernel.Proofs.Direct.NicAdmin
