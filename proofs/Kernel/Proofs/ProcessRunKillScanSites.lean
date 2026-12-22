import Kernel.Proofs.ProcessRunKillSites
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.FamilyExecPreSites
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.ProcessKill
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip201dbd : Site 0x201dbd (Form.xor32X 0x45 0xed) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201dc0 : Site 0x201dc0 (Form.load32X 0x41 2 (.base 13 (.d32 0x20d4c0))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201dc7 : Site 0x201dc7 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201dc9 : Site 0x201dc9 (Direct.PrepMap.test32 0xd2) :=
  ⟨PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201dcb : Site 0x201dcb (Form.jcc 4 0x53) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201dd4 : Site 0x201dd4 (Form.jcc 5 0x4a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201dd6 : Site 0x201dd6 (Form.load32X 0x41 0 (.base 13 (.d32 0x20d4c8))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201de5 : Site 0x201de5 (Form.jcc 5 0x28) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201de7 : Site 0x201de7 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201de9 : Site 0x201de9 (Form.imm32 0xb9 0) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201dee : Site 0x201dee (Form.test64 0x48 0xdb) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201df1 : Site 0x201df1 (Form.jcc 4 0x2d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201df3 : Site 0x201df3 (Form.imm83 .cmp .legacy 0xfa 3) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201df6 : Site 0x201df6 (Form.jcc 4 0x28) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201df8 : Site 0x201df8 (Form.lea 0x49 7 (.base 13 (.d32 0x20d210))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201dff : Site 0x201dff (Form.imm32 0xbe 9) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e04 : Site 0x201e04 (Form.call 0xfffff167) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e09 : Site 0x201e09 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e0b : Site 0x201e0b (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e0d : Site 0x201e0d (Form.jmp8 0x11) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e0f : Site 0x201e0f (Form.signed32 0x48 0xc0 0xffffffff) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201e16 : Site 0x201e16 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e18 : Site 0x201e18 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e20 : Site 0x201e20 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e22 : Site 0x201e22 (Form.jcc 4 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e24 : Site 0x201e24 (Form.addImm32 0x49 0xc5 0x390) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201e2b : Site 0x201e2b (Form.cmpImm32 0x49 0xfd 0x3900) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201e32 : Site 0x201e32 (Form.jcc 5 0x8c) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e34 : Site 0x201e34 (Form.jmp8 0x03) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e36 : Site 0x201e36 (Form.move 0x49 0xc6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessKill

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessKill.ip201dbd
slot_rule ProcessKill.ip201dc0
slot_rule ProcessKill.ip201dc7
slot_rule ProcessKill.ip201dc9
slot_rule ProcessKill.ip201dcb
slot_rule ProcessKill.ip201dd4
slot_rule ProcessKill.ip201dd6
slot_rule ProcessKill.ip201de5
slot_rule ProcessKill.ip201de7
slot_rule ProcessKill.ip201de9
slot_rule ProcessKill.ip201dee
slot_rule ProcessKill.ip201df1
slot_rule ProcessKill.ip201df3
slot_rule ProcessKill.ip201df6
slot_rule ProcessKill.ip201df8
slot_rule ProcessKill.ip201dff
slot_rule ProcessKill.ip201e04
slot_rule ProcessKill.ip201e09
slot_rule ProcessKill.ip201e0b
slot_rule ProcessKill.ip201e0d
slot_rule ProcessKill.ip201e0f
slot_rule ProcessKill.ip201e16
slot_rule ProcessKill.ip201e18
slot_rule ProcessKill.ip201e20
slot_rule ProcessKill.ip201e22
slot_rule ProcessKill.ip201e24
slot_rule ProcessKill.ip201e2b
slot_rule ProcessKill.ip201e32
slot_rule ProcessKill.ip201e34
slot_rule ProcessKill.ip201e36

end Kernel.Proofs.Direct.SlotModel
