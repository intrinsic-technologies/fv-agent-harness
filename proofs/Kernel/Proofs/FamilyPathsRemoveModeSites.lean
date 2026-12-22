import Kernel.Proofs.FamilyPathsRemoveSites
import Kernel.Proofs.FamilyWait4Slot

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20481b : Site 0x20481b (Direct.EntryRestore.Nic.Wait.mask 2 (.base 1 (.d32 0x222af0))) :=
  ⟨EntryRestore.Nic.Wait.mask_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.EntryRestore.Nic.Wait.mask_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204821 : Site 0x204821 (Form.signed32 0x48 0xc0 0xffffffec) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204828 : Site 0x204828 (Direct.PrepMap.cmpImm32 0xfa 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20482e : Site 0x20482e (Form.jcc 5 0xbf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204830 : Site 0x204830 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204837 : Site 0x204837 (Form.test64 0x48 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20483a : Site 0x20483a (Form.jcc 4 0xb3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20483c : Site 0x20483c (Form.cmpMem8Imm8 (.rip 0x424bbd) 0) :=
  ⟨Form.cmpMem8Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204843 : Site 0x204843 (Form.jcc 4 0xaa) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204845 : Site 0x204845 (Form.load32 0 (.base 5 (.d8 0xf0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204848 : Site 0x204848 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20484f : Site 0x20484f (Form.load32 2 (.base 0 (.d32 0x222af4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204855 : Site 0x204855 (Form.load32 0 (.base 0 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20485b : Site 0x20485b (Form.move32 0xc6) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20485d : Site 0x20485d (Form.shr32 0xee 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204860 : Site 0x204860 (Form.cmpRegMem32 2 (.base 3 (.d32 0x2bc))) :=
  ⟨Form.cmpRegMem32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204866 : Site 0x204866 (Form.cmov32 5 0xf0) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204869 : Site 0x204869 (Form.not32 0xd6) :=
  ⟨Form.not32_ok _ rfl rfl, Form.not32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20486b : Site 0x20486b (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204872 : Site 0x204872 (Form.testF6 (.rex 0x40) 0xc6 3) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204876 : Site 0x204876 (Form.jcc32 5 0xffffff73) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049bb : Site 0x2049bb (Direct.EntryRestore.Nic.Wait.mask 6 (.base 2 (.d32 0x222af0))) :=
  ⟨EntryRestore.Nic.Wait.mask_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.EntryRestore.Nic.Wait.mask_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2049c1 : Site 0x2049c1 (Form.signed32 0x48 0xc0 0xffffffeb) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049c8 : Site 0x2049c8 (Direct.PrepMap.cmpImm32 0xfe 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049ce : Site 0x2049ce (Form.jcc 4 0xbf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049d0 : Site 0x2049d0 (Form.load32 0 (.base 5 (.d8 0xf0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049d3 : Site 0x2049d3 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049da : Site 0x2049da (Form.load32 6 (.base 0 (.d32 0x222af4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049e0 : Site 0x2049e0 (Form.load32 0 (.base 0 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049e6 : Site 0x2049e6 (Form.move32 0xc7) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049e8 : Site 0x2049e8 (Form.shr32 0xef 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049eb : Site 0x2049eb (Form.cmpRegMem32 6 (.base 3 (.d32 0x2bc))) :=
  ⟨Form.cmpRegMem32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049f1 : Site 0x2049f1 (Form.cmov32 5 0xf8) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049f4 : Site 0x2049f4 (Form.not32 0xd7) :=
  ⟨Form.not32_ok _ rfl rfl, Form.not32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2049f6 : Site 0x2049f6 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2049fd : Site 0x2049fd (Form.testF6 (.rex 0x40) 0xc7 3) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204a01 : Site 0x204a01 (Form.jcc 5 0x8c) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
