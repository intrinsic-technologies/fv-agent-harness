import Kernel.Proofs.DirectExtra
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.FamilyPathsDenied
import Kernel.Proofs.FamilyWait4Slot
import Kernel.Proofs.MemCmpFamilyRules
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamily
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.ShiftFamilyRegs

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem pathsAndRex_ok (r m : UInt8) (v : BitVec 32) (hr : (ImmMode.rex r).Valid)
    (hm : modrmMod m = 3) (hu : modrmReg m = ImmOp.band.ext) :
    Verified (imm81 .band (.rex r) m v) := by
  dsimp only [imm81,immGroup,ImmMode.code,ImmMode.width,ImmMode.word,ImmMode.rm]
  refine alu_ok (.inr rfl) ?_
  intro _ s h code low
  exact IRQ.Library.X86Proofs.and_r32_imm32_rex_step s h _ m v hr hm hu code low

theorem pathsOrRex_ok (r m : UInt8) (v : BitVec 32) (hr : (ImmMode.rex r).Valid)
    (hm : modrmMod m = 3) (hu : modrmReg m = ImmOp.bor.ext) :
    Verified (imm81 .bor (.rex r) m v) := by
  dsimp only [imm81,immGroup,ImmMode.code,ImmMode.width,ImmMode.word,ImmMode.rm]
  refine alu_ok (.inr rfl) ?_
  intro _ s h code low
  exact IRQ.Library.X86Proofs.or_r32_imm32_rex_step s h _ m v hr hm hu code low

end Kernel.Proofs.Direct.Form

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

slot_rule Form.and64_ok
slot_rule Form.cmpMem32Imm8_ok
slot_rule Form.pathsAndRex_ok
slot_rule Form.pathsOrRex_ok
slot_rule Form.sar64_ok

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2045f9 : Site 0x2045f9 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045fa : Site 0x2045fa (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2045fd : Site 0x2045fd (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2045ff : Site 0x2045ff (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204601 : Site 0x204601 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204603 : Site 0x204603 (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204605 : Site 0x204605 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204606 : Site 0x204606 (Form.subImm8 0x48 0xec 0x28) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20460a : Site 0x20460a (Form.move 0x49 0xd6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20460d : Site 0x20460d (Form.lea 0x48 1 (.base 5 (.d8 0xcc))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204611 : Site 0x204611 (Form.lea 0x4c 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204615 : Site 0x204615 (Form.imm32 0xba 0x629300) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20461a : Site 0x20461a (Form.imm32X 0x41 0xb9 0x629400) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204620 : Site 0x204620 (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204623 : Site 0x204623 (Form.call 0xfffff8e8) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204628 : Site 0x204628 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20462b : Site 0x20462b (Form.jcc 4 0x17) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20462d : Site 0x20462d (Form.add8 0x48 0xc4 0x28) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204631 : Site 0x204631 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204632 : Site 0x204632 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204634 : Site 0x204634 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204636 : Site 0x204636 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204638 : Site 0x204638 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20463a : Site 0x20463a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20463b : Site 0x20463b (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip204644 : Site 0x204644 (Form.cmpMem32Imm8 (.base 5 (.d8 0xd0)) 0xff) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204648 : Site 0x204648 (Form.signed32 0x48 0xc0 0xffffffef) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20464f : Site 0x20464f (Form.jcc 5 0xdc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204651 : Site 0x204651 (Form.cmpMem8Imm8 (.rip 0x424da8) 0) :=
  ⟨Form.cmpMem8Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204658 : Site 0x204658 (Form.jcc 4 0xd3) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20465a : Site 0x20465a (Form.load32 0 (.base 5 (.d8 0xcc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20465d : Site 0x20465d (Form.store64 0x48 0 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204661 : Site 0x204661 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204668 : Site 0x204668 (Form.cmpMem32Imm8 (.base 0 (.d32 0x222afc)) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20466f : Site 0x20466f (Form.jcc32 4 0x12a) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204675 : Site 0x204675 (Form.load32 6 (.base 3 (.d32 0x2bc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20467b : Site 0x20467b (Form.load32 1 (.base 0 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204681 : Site 0x204681 (Form.move32 0xca) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204683 : Site 0x204683 (Form.shr32 0xea 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204686 : Site 0x204686 (Form.store32 6 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204689 : Site 0x204689 (Form.cmpMem32Reg 6 (.base 0 (.d32 0x222af4))) :=
  ⟨Form.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Reg_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20468f : Site 0x20468f (Form.cmov32 5 0xd1) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204692 : Site 0x204692 (Form.not32 0xd2) :=
  ⟨Form.not32_ok _ rfl rfl, Form.not32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204694 : Site 0x204694 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20469b : Site 0x20469b (Form.testF6 .legacy 0xc2 3) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20469e : Site 0x20469e (Form.jcc 5 0x8d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046a0 : Site 0x2046a0 (Form.signed32 0x48 0xc1 0xffffffe4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2046a7 : Site 0x2046a7 (Form.cmpMem8 0x48 (.rip 0x224c31) 0xff) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046af : Site 0x2046af (Form.jcc32 4 0xf9) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046b5 : Site 0x2046b5 (Form.imm81 .band (.rex 0x41) 0xe6 0x1ff) :=
  ⟨Form.pathsAndRex_ok _ _ _ (by decide) (by decide) (by decide), Form.imm81_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046bc : Site 0x2046bc (Form.imm81 .bor (.rex 0x41) 0xce 0x4000) :=
  ⟨Form.pathsOrRex_ok _ _ _ (by decide) (by decide) (by decide), Form.imm81_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046c3 : Site 0x2046c3 (Form.imm32X 0x41 0xbd 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2046c9 : Site 0x2046c9 (Form.imm32X 0x41 0xbc 0x224b70) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2046cf : Site 0x2046cf (Form.store64 0x4c 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046d3 : Site 0x2046d3 (Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046e0 : Site 0x2046e0 (Form.mulImm32 0x49 0xdd 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2046e7 : Site 0x2046e7 (Form.load64 0x4c 7 (.base 3 (.d32 0x222ae0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046ee : Site 0x2046ee (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2046f1 : Site 0x2046f1 (Form.jcc32 5 0x83) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2046f7 : Site 0x2046f7 (Form.lea 0x4c 6 (.base 3 (.d32 0x222ae0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2046fe : Site 0x2046fe (Form.imm32 0xba 0x2068) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204703 : Site 0x204703 (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204706 : Site 0x204706 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204708 : Site 0x204708 (Form.call 0x27e3) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20470d : Site 0x20470d (Form.load64 0x48 0 (.rip 0x224bcc)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204714 : Site 0x204714 (Form.store64 0x49 0 (.base 14 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204717 : Site 0x204717 (Form.load64 0x4c 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20471b : Site 0x20471b (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20471e : Site 0x20471e (Form.store64 0x48 0 (.rip 0x224bbb)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204725 : Site 0x204725 (Form.store32X 0x44 6 (.base 3 (.d32 0x222af0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20472c : Site 0x20472c (Form.load32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20472f : Site 0x20472f (Form.store32 0 (.base 3 (.d32 0x222af4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204735 : Site 0x204735 (Form.load64 0x48 0 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204739 : Site 0x204739 (Form.store32 0 (.base 3 (.d32 0x222af8))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20473f : Site 0x20473f (Form.legacyStoreImm32 (.base 3 (.d32 0x222afc)) 1) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204749 : Site 0x204749 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20474b : Site 0x20474b (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204750 : Site 0x204750 (Form.read8 1 (.base 0 (.d32 0x629400))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204757 : Site 0x204757 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204759 : Site 0x204759 (Form.jcc 4 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20475b : Site 0x20475b (Form.store8X 0x41 1 (.sib 12 (some 0) 0 .none)) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20475f : Site 0x20475f (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204762 : Site 0x204762 (Form.compare8 0x48 0xf8 0x3c) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204766 : Site 0x204766 (Form.jcc 5 0xe8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204768 : Site 0x204768 (Form.imm32 0xb8 0x3c) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20476d : Site 0x20476d (Form.move32 0xc0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20476f : Site 0x20476f (Form.legacyStoreImm8 (.sib 3 (some 0) 0 (.d32 0x222b08)) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204777 : Site 0x204777 (Form.move 0x4c 0xe8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20477a : Site 0x20477a (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20477d : Site 0x20477d (Form.jcc 4 0x2c) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20477f : Site 0x20477f (Form.inc64 0x49 0xc5) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204782 : Site 0x204782 (Form.addImm32 0x49 0xc4 0x2068) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204789 : Site 0x204789 (Form.cmpImm32 0x49 0xfd 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204790 : Site 0x204790 (Form.jcc32 5 0xffffff4a) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204796 : Site 0x204796 (Form.signed32 0x48 0xc1 0xffffffe4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20479d : Site 0x20479d (Form.jmp8 0xf) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20479f : Site 0x20479f (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2047a6 : Site 0x2047a6 (Form.jmp32 0xfffffe82) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047ab : Site 0x2047ab (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047ae : Site 0x2047ae (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047b1 : Site 0x2047b1 (Form.sar64 0x48 0xf8 0x3f) :=
  ⟨Form.sar64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.sar64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047b5 : Site 0x2047b5 (Form.and64 0x48 0xc8) :=
  ⟨Form.and64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.and64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2047b8 : Site 0x2047b8 (Form.jmp32 0xfffffe70) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
