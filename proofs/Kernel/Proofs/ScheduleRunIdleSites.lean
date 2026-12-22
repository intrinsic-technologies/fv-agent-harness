import Kernel.Proofs.FamilySites
import Kernel.Proofs.HighCopyStackRxSites
import Kernel.Proofs.SysTransitionCall

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

theorem idle_pin : Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip = 0x201e60 := rfl

theorem ip201e60 : Site 0x201e60 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e61 : Site 0x201e61 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e64 : Site 0x201e64 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e65 : Site 0x201e65 (Form.jmp32 0x66a6) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f00 : Site 0x201f00 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f01 : Site 0x201f01 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f04 : Site 0x201f04 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f05 : Site 0x201f05 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f06 : Site 0x201f06 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f10 : Site 0x201f10 (Form.call 0xffffff4b) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f15 : Site 0x201f15 (Form.cmp32 0xf8 0xff) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201f18 : Site 0x201f18 (Direct.PrepMap.cmov32 5 0xd8) :=
  ⟨PrepMap.cmov32_ok _ _ rfl, FamilySample.ip201f18.stable,
    FamilySample.ip201f18.bytes, FamilySample.ip201f18.trace⟩

theorem ip201f1b : Site 0x201f1b (Form.jcc 4 0xf3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f1d : Site 0x201f1d (Form.move32 0xd8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201f1f : Site 0x201f1f (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f23 : Site 0x201f23 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f24 : Site 0x201f24 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201f25 : Site 0x201f25 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
