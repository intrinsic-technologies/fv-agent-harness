import Kernel.Proofs.WordCompareOpenInc
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.UserCopyRunSlotLeaf

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip202160 : Site 0x202160 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202161 : Site 0x202161 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202164 : Site 0x202164 (Direct.PrepMap.lea32 1 (.base 7 (.d8 0xff))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202167 : Site 0x202167 (Form.move32 0xf0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202169 : Site 0x202169 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202170 : Site 0x202170 (Form.lea 0x4c 0 (.base 0 (.d32 0x222b00))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202177 : Site 0x202177 (Form.imm32X 0x41 0xb9 0x211d60) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20217d : Site 0x20217d (Direct.PrepCert.Form.xor32X 0x45 0xd2) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202180 : Site 0x202180 (Direct.RandomRun.load32X 0x45 3 (.base 9 .none)) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202183 : Site 0x202183 (Direct.PrepMap.test32X 0x45 0xdb) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202186 : Site 0x202186 (Form.jcc 5 0x38) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202188 : Site 0x202188 (Form.storeImm32 0x41 (.base 9 .none) 1) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20218f : Site 0x20218f (Form.store32X 0x41 7 (.base 9 (.d8 4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202193 : Site 0x202193 (Form.store32X 0x41 6 (.base 9 (.d8 8))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202197 : Site 0x202197 (Form.store32X 0x41 2 (.base 9 (.d8 0xc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20219b : Site 0x20219b (Form.storeImm 0x49 (.base 9 (.d8 0x10)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021a3 : Site 0x2021a3 (Form.move 0x4c 0xd0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021a6 : Site 0x2021a6 (Form.cmp32 0xf9 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021a9 : Site 0x2021a9 (Form.jcc 7 0x15) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021ab : Site 0x2021ab (incMem32X 0x41 (.base 8 .none)) :=
  ⟨incMem32X_ok _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    incMem32X_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2021ae : Site 0x2021ae (Form.move 0x4c 0xd0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021b1 : Site 0x2021b1 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021c0 : Site 0x2021c0 (Direct.PrepMap.test32X 0x45 0xdb) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2021c3 : Site 0x2021c3 (Form.jcc 4 0x17) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021c5 : Site 0x2021c5 (Form.inc64 0x49 0xc2) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021c8 : Site 0x2021c8 (Form.add8 0x49 0xc1 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021cc : Site 0x2021cc (Form.cmpImm32 0x49 0xfa 0x80) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021d3 : Site 0x2021d3 (Form.jcc 5 0xab) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021d5 : Site 0x2021d5 (Form.signed32 0x48 0xc0 0xffffffe8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2021dc : Site 0x2021dc (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2021dd : Site 0x2021dd (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
