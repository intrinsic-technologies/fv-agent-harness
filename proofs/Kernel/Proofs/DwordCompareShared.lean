import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.UserMapRunCmp

namespace Kernel.Proofs.Direct.DwordCompare
open X86Proofs ProcessRun UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip201839 : Site 0x201839 (cmpMem32Reg 0 (.rip 0xb9b9)) :=
  ⟨cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpMem32Reg_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20184b : Site 0x20184b (cmpMem32Reg 0 (.rip 0xb99f)) :=
  ⟨cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpMem32Reg_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209287 : Site 0x209287 (cmpDword (.base 5 (.d8 0xd4)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2093de : Site 0x2093de (cmpDword (.base 5 (.d8 0xd4)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209496 : Site 0x209496 (cmpDword (.rip 0x42153b) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2094b6 : Site 0x2094b6 (cmpDword (.base 7 (.d32 0x2c0)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2094c3 : Site 0x2094c3 (cmpDword (.rip 0x42150e) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209690 : Site 0x209690 (cmpDword (.rip 0x421341) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2096d0 : Site 0x2096d0 (cmpDword (.base 7 (.d32 0x2c0)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2096e4 : Site 0x2096e4 (cmpDword (.rip 0x4212ed) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.DwordCompare
