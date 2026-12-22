import Kernel.Proofs.NicAdminGetcwdSites
import Kernel.Proofs.RegisterMoves
import Kernel.Proofs.RegisterExtra
import Kernel.Proofs.IntegerRules
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ByteMoves
import Kernel.Proofs.MoveRules
import Kernel.Proofs.PrepCopyExtra
import Kernel.Proofs.ShiftFamilyUnary
import Kernel.Proofs.BranchJump
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.FamilyExecPreArgvStr

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204f00 : Site 0x204f00 (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f02 : Site 0x204f02 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f09 : Site 0x204f09 (Form.store64 0x48 0 (.base 5 (.d8 0xa8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f0d : Site 0x204f0d (Form.lea 0x4c 5 (.base 0 (.d32 0x222b08))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f14 : Site 0x204f14 (Form.imm32 0xbe 0x3c) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f19 : Site 0x204f19 (Form.move 0x4c 0xef) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f1c : Site 0x204f1c (Form.move 0x49 0xcc) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f1f : Site 0x204f1f (Form.call 0x20cc) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f24 : Site 0x204f24 (Form.move 0x4c 0xe1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f27 : Site 0x204f27 (Form.lea 0x4c 4 (.base 0 (.d8 0x01))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f2b : Site 0x204f2b (Form.cmp64 0x4d 0xf4) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f2e : Site 0x204f2e (Form.jcc 7 0x37) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f30 : Site 0x204f30 (Form.store8 3 (.base 5 (.d8 0xd7))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide), Form.store8_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f33 : Site 0x204f33 (Form.move 0x4c 0xf3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f39 : Site 0x204f39 (Form.lea 0x48 7 (.base 3 (.d32 0x629300))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f40 : Site 0x204f40 (Form.move 0x4c 0xee) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f43 : Site 0x204f43 (Form.move 0x48 0xc2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f46 : Site 0x204f46 (Form.call 0x1f15) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f4b : Site 0x204f4b (Form.legacyStoreImm8 (.base 3 (.d32 0x6292ff)) 0x2f) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f52 : Site 0x204f52 (Form.dec64 0x48 0xcb) :=
  ⟨Form.dec64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.dec64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f55 : Site 0x204f55 (Form.store64 0x48 3 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f59 : Site 0x204f59 (Form.read8 3 (.base 5 (.d8 0xd7))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f5d : Site 0x204f5d (Form.load64 0x48 0 (.base 5 (.d8 0xa8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f61 : Site 0x204f61 (Form.load32 1 (.base 0 (.d32 0x222af8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f67 : Site 0x204f67 (Form.cmp64 0x4d 0xf4) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f6a : Site 0x204f6a (Form.jcc 7 0x3a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f6c : Site 0x204f6c (Form.test32 0xc9) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f6e : Site 0x204f6e (Form.setByte 4 0xc3) :=
  ⟨Form.setByte_ok _ _ (by decide) (by decide), Form.setByte_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f71 : Site 0x204f71 (Form.jcc 4 0x33) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f73 : Site 0x204f73 (Form.load64 0x4c 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f7a : Site 0x204f7a (Form.jcc 5 0x84) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f7c : Site 0x204f7c (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f83 : Site 0x204f83 (Form.load64 0x48 6 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f87 : Site 0x204f87 (Form.load64 0x48 7 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f8b : Site 0x204f8b (Form.load64 0x48 2 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f8f : Site 0x204f8f (Form.testF6 .legacy 0xc3 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f92 : Site 0x204f92 (Form.jcc 5 0x35) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f94 : Site 0x204f94 (Form.jmp8 0x6a) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fa6 : Site 0x204fa6 (Form.load64 0x48 6 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204faa : Site 0x204faa (Form.load64 0x48 7 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fae : Site 0x204fae (Form.load64 0x48 2 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fb2 : Site 0x204fb2 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fb9 : Site 0x204fb9 (Form.testF6 .legacy 0xc3 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fbc : Site 0x204fbc (Form.jcc 5 0x0b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204fbe : Site 0x204fbe (Form.jmp8 0x40) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.ProcessRun
open X86Proofs

theorem ip204f36 : Site 0x204f36 (Form.sub64 0x48 0xc3) :=
  ⟨Form.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.sub64_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204f77 : Site 0x204f77 (Form.dec32X 0x41 0xcf) :=
  ⟨Form.dec32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.dec32X_local _ _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
slot_rule ProcessRun.ip204f00
slot_rule ProcessRun.ip204f02
slot_rule ProcessRun.ip204f09
slot_rule ProcessRun.ip204f0d
slot_rule ProcessRun.ip204f14
slot_rule ProcessRun.ip204f19
slot_rule ProcessRun.ip204f1c
slot_rule ProcessRun.ip204f1f
slot_rule ProcessRun.ip204f24
slot_rule ProcessRun.ip204f27
slot_rule ProcessRun.ip204f2b
slot_rule ProcessRun.ip204f2e
slot_rule ProcessRun.ip204f30
slot_rule ProcessRun.ip204f33
slot_rule ProcessRun.ip204f36
slot_rule ProcessRun.ip204f39
slot_rule ProcessRun.ip204f40
slot_rule ProcessRun.ip204f43
slot_rule ProcessRun.ip204f46
slot_rule ProcessRun.ip204f4b
slot_rule ProcessRun.ip204f52
slot_rule ProcessRun.ip204f55
slot_rule ProcessRun.ip204f59
slot_rule ProcessRun.ip204f5d
slot_rule ProcessRun.ip204f61
slot_rule ProcessRun.ip204f67
slot_rule ProcessRun.ip204f6a
slot_rule ProcessRun.ip204f6c
slot_rule ProcessRun.ip204f6e
slot_rule ProcessRun.ip204f71
slot_rule ProcessRun.ip204f73
slot_rule Form.dec32X_ok
slot_rule ProcessRun.ip204f77
slot_rule ProcessRun.ip204f7a
slot_rule ProcessRun.ip204f7c
slot_rule ProcessRun.ip204f83
slot_rule ProcessRun.ip204f87
slot_rule ProcessRun.ip204f8b
slot_rule ProcessRun.ip204f8f
slot_rule ProcessRun.ip204f92
slot_rule ProcessRun.ip204f94
slot_rule ProcessRun.ip204fa6
slot_rule ProcessRun.ip204faa
slot_rule ProcessRun.ip204fae
slot_rule ProcessRun.ip204fb2
slot_rule ProcessRun.ip204fb9
slot_rule ProcessRun.ip204fbc
slot_rule ProcessRun.ip204fbe
end Kernel.Proofs.Direct.SlotModel
