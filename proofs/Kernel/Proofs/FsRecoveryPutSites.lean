import Kernel.Proofs.FsRecoveryCloseForms
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2021e0 : Site 0x2021e0 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021e2 : Site 0x2021e2 (Form.lea 0x48 0 (.sib 0 (some 0) 1 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021e6 : Site 0x2021e6 (Form.load32 1 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021ed : Site 0x2021ed (Direct.PrepMap.test32 0xc9) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021ef : Site 0x2021ef (Form.jcc 4 0xe) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021f1 : Site 0x2021f1 (Form.lea 0x48 2 (.abs (some 0) 3 0x211d60)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021f9 : Site 0x2021f9 (Direct.RandomRun.dec32 0xc9) :=
  ⟨SlotModel.RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021fb : Site 0x2021fb (Form.store32 1 (.base 2 .none)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021fd : Site 0x2021fd (Form.jcc 4 1) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021ff : Site 0x2021ff (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip202200 : Site 0x202200 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202201 : Site 0x202201 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202204 : Site 0x202204 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202205 : Site 0x202205 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202206 : Site 0x202206 (Form.lea 0x48 3 (.abs (some 0) 3 0x211d64)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20220e : Site 0x20220e (Form.load32 1 (.abs (some 0) 3 0x211d64)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202215 : Site 0x202215 (Direct.PrepMap.lea32 2 (.base 1 (.d8 0xff))) :=
  ⟨SlotModel.PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202218 : Site 0x202218 (Form.cmp32 0xfa 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20221b : Site 0x20221b (Form.jcc 2 0x3e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20221d : Site 0x20221d (Form.cmp32 0xf9 3) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202220 : Site 0x202220 (Form.jcc 4 0x54) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202222 : Site 0x202222 (Form.cmp32 0xf9 4) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202225 : Site 0x202225 (Form.jcc32 5 0x82) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20222b : Site 0x20222b (Form.load32 0 (.abs (some 0) 3 0x211d68)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202232 : Site 0x202232 (Form.mulImm32 0x48 0xc0 0x1018) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202239 : Site 0x202239 (Form.load32 1 (.base 0 (.d32 0x212968))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20223f : Site 0x20223f (Direct.RandomRun.dec32 0xc9) :=
  ⟨SlotModel.RandomRun.dec32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202241 : Site 0x202241 (Form.store32 1 (.base 0 (.d32 0x212968))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202247 : Site 0x202247 (orLoad32 1 (.base 0 (.d32 0x212964))) :=
  ⟨orLoad32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    orLoad32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20224d : Site 0x20224d (Form.jcc 5 0x5e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20224f : Site 0x20224f (Fork.storeImm32 (.base 0 (.d32 0x212960)) 0) :=
  ⟨Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202259 : Site 0x202259 (Form.jmp8 0x47) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20225b : Site 0x20225b (Form.load32 7 (.abs (some 0) 3 0x211d68)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202262 : Site 0x202262 (Form.mulImm32 0x48 0xc7 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202269 : Site 0x202269 (decMem32 (.base 0 (.d32 0x222b00))) :=
  ⟨decMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    decMem32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20226f : Site 0x20226f (Form.call 0x106c) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202274 : Site 0x202274 (Form.jmp8 0x37) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202276 : Site 0x202276 (Form.load32 0 (.abs (some 0) 3 0x211d68)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20227d : Site 0x20227d (Form.mulImm32 0x48 0xc0 0x1018) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202284 : Site 0x202284 (decMem32 (.base 0 (.d32 0x212964))) :=
  ⟨decMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    decMem32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20228a : Site 0x20228a (Form.jcc 5 0x21) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20228c : Site 0x20228c (Direct.ProcessRun.cmpDword (.base 0 (.d32 0x212968)) 0) :=
  ⟨SlotModel.ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202293 : Site 0x202293 (Form.jcc 5 0x18) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202295 : Site 0x202295 (Form.lea 0x48 1 (.base 0 (.d32 0x212960))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20229c : Site 0x20229c (Fork.storeImm32 (.base 1 .none) 0) :=
  ⟨Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022a2 : Site 0x2022a2 (Form.storeImm 0x48 (.base 0 (.d32 0x21296c)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022ad : Site 0x2022ad (Fork.storeImm32 (.base 3 .none) 0) :=
  ⟨Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022b3 : Site 0x2022b3 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022b7 : Site 0x2022b7 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022b8 : Site 0x2022b8 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2022b9 : Site 0x2022b9 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
