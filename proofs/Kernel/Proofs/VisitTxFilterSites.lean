import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.FamilyVmMmapSites
import Kernel.Proofs.FamilyFilesLookupSites
import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.DwordCompareRegsSlot
import Kernel.Proofs.WordCompareSlot

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem extendR9 (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (Direct.ProcRecovery.movzx16X rex m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_r16_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm hc lo
  simp only [sc,Operand.read_reg16] at step
  exact step

theorem ip2065bf : Site 0x2065bf (Direct.ProcRecovery.movzx16 0xc0) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2065c2 : Site 0x2065c2 (Form.cmp3D 0x800) :=
  ⟨Form.cmp3D_ok _, Form.cmp3D_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2065c7 : Site 0x2065c7 (Form.jcc32 5 0x11b) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2065d1 : Site 0x2065d1 (Form.jcc32 5 0x111) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2065df : Site 0x2065df (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2065e1 : Site 0x2065e1 (Direct.FsRun.FamilyFiles.cmp16Imm 0xf9 0x28) :=
  ⟨FsRun.FamilyFiles.cmp16Imm_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2065e5 : Site 0x2065e5 (Form.jcc32 2 0xff) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2065eb : Site 0x2065eb (Direct.ProcRecovery.movzx16 0xc9) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2065ee : Site 0x2065ee (Direct.PrepMap.lea32X 0x44 0 (.base 1 (.d8 0xe))) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2065f2 : Site 0x2065f2 (Form.cmp64 0x49 0xd0) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2065f5 : Site 0x2065f5 (Form.jcc32 5 0xef) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206603 : Site 0x206603 (Direct.PrepMap.and32Imm8 0xe0 0x3f) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206606 : Site 0x206606 (Direct.PrepPci.shl32 0xe0 8) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20660c : Site 0x20660c (Form.jcc32 5 0xd6) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206616 : Site 0x206616 (Form.jcc32 5 0xcc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206620 : Site 0x206620 (Form.move32 0xd0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206622 : Site 0x206622 (Direct.PrepPci.shl32 0xe0 0x18) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20662a : Site 0x20662a (Direct.PrepCert.Form.move32X 0x45 0xc8) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20662d : Site 0x20662d (Form.shl32X 0x41 0xe0 0x10) :=
  ⟨Form.shl32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.shl32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206631 : Site 0x206631 (Direct.PrepPci.or32X 0x41 0xc0) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206638 : Site 0x206638 (Direct.PrepPci.shl32 0xe0 8) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20663b : Site 0x20663b (Direct.PrepPci.or32X 0x44 0xc0) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206643 : Site 0x206643 (Direct.PrepPci.or32X 0x41 0xc0) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206646 : Site 0x206646 (Form.cmpRegMem32X 0x44 0 (.base 7 (.d8 0xc))) :=
  ⟨Form.cmpRegMem32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20664a : Site 0x20664a (Form.jcc32 5 0x98) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206655 : Site 0x206655 (Direct.PrepCert.Form.move32X 0x44 0xc0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206658 : Site 0x206658 (Direct.PrepPci.shl32 0xe0 0x18) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206660 : Site 0x206660 (Direct.PrepCert.Form.move32X 0x45 0xd3) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206663 : Site 0x206663 (Form.shl32X 0x41 0xe3 0x10) :=
  ⟨Form.shl32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.shl32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206667 : Site 0x206667 (Direct.PrepPci.or32X 0x41 0xc3) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20666e : Site 0x20666e (Direct.PrepPci.shl32 0xe0 8) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206671 : Site 0x206671 (Direct.PrepPci.or32X 0x44 0xd8) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206679 : Site 0x206679 (Direct.PrepPci.or32X 0x41 0xc3) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20667c : Site 0x20667c (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20667e : Site 0x20667e (Form.cmpRegMem32X 0x44 3 (.base 7 (.d8 0x10))) :=
  ⟨Form.cmpRegMem32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206682 : Site 0x206682 (Form.jcc 5 0x66) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206684 : Site 0x206684 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206685 : Site 0x206685 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206688 : Site 0x206688 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206689 : Site 0x206689 (Form.signed32 0x49 0xc3 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20669a : Site 0x20669a (Direct.ProcRecovery.movzx16 0xdb) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20669d : Site 0x20669d (Direct.PrepMap.add32 0xd8) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20669f : Site 0x20669f (Form.add8 0x49 0xc3 2) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066a3 : Site 0x2066a3 (Form.compare8 0x49 0xfb 0x12) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066a7 : Site 0x2066a7 (Form.jcc 2 0xe7) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066a9 : Site 0x2066a9 (Form.cmp3D 0x10000) :=
  ⟨Form.cmp3D_ok _, Form.cmp3D_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066ae : Site 0x2066ae (Form.jcc 2 0x14) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066b0 : Site 0x2066b0 (Direct.PrepCert.Form.move32X 0x41 0xc3) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066b3 : Site 0x2066b3 (Direct.UserAlloc.shr32X 0x41 0xeb 0x10) :=
  ⟨UserAlloc.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066b7 : Site 0x2066b7 (Direct.ProcRecovery.movzx16 0xc0) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066ba : Site 0x2066ba (Direct.PrepMap.add32X 0x44 0xd8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066bd : Site 0x2066bd (Form.cmp3D 0xffff) :=
  ⟨Form.cmp3D_ok _, Form.cmp3D_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066c2 : Site 0x2066c2 (Form.jcc 7 0xec) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066c4 : Site 0x2066c4 (Form.cmp3D 0xffff) :=
  ⟨Form.cmp3D_ok _, Form.cmp3D_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066c9 : Site 0x2066c9 (Form.jcc 5 0x18) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066cf : Site 0x2066cf (Form.cmp32 0xf8 0x50) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066d2 : Site 0x2066d2 (Form.jcc 2 0xf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066d4 : Site 0x2066d4 (Direct.PrepMap.lea32X 0x44 3 (.base 1 (.d8 0xec))) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066d8 : Site 0x2066d8 (Form.shr32 0xe8 2) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066db : Site 0x2066db (Direct.PrepMap.and32Imm8 0xe0 0xfc) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066de : Site 0x2066de (Direct.PrepMap.cmpReg32X 0x41 0xc3) :=
  ⟨PrepMap.cmpReg32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066e1 : Site 0x2066e1 (Form.jcc 3 8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066e3 : Site 0x2066e3 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066e5 : Site 0x2066e5 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066e6 : Site 0x2066e6 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066e7 : Site 0x2066e7 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip2066f3 : Site 0x2066f3 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066f9 : Site 0x2066f9 (Form.jcc 5 0xea) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2066fb : Site 0x2066fb (Direct.PrepPci.shl32 0xe2 8) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2066fe : Site 0x2066fe (Direct.PrepPci.or32X 0x44 0xca) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20670e : Site 0x20670e (Direct.ProcRecovery.movzx16 0xff) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206711 : Site 0x206711 (Form.shl32X 0x41 0xe0 8) :=
  ⟨Form.shl32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.shl32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206715 : Site 0x206715 (Direct.PrepPci.or32X 0x45 0xd0) :=
  ⟨PrepPci.or32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20671d : Site 0x20671d (Direct.ProcRecovery.movzx16X 0x45 0xc9) :=
  ⟨extendR9 _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206721 : Site 0x206721 (Direct.PrepMap.add32 0xd1) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206723 : Site 0x206723 (Direct.PrepMap.add32X 0x44 0xc1) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206726 : Site 0x206726 (Direct.PrepMap.add32 0xf9) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206728 : Site 0x206728 (Direct.PrepMap.add32X 0x44 0xc9) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20672b : Site 0x20672b (Direct.PrepMap.add32Imm8 0xc1 0xf2) :=
  ⟨PrepMap.add32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20672e : Site 0x20672e (Direct.PrepCert.Form.cmp32X 0x41 0xfb 2) :=
  ⟨PrepCert.Form.cmp32X_bus _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206732 : Site 0x206732 (Form.jcc 2 0x23) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206734 : Site 0x206734 (Direct.PrepCert.Form.move32X 0x44 0xda) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206737 : Site 0x206737 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206739 : Site 0x206739 (Form.move 0x48 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206745 : Site 0x206745 (Direct.ProcRecovery.movzx16 0xc0) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206748 : Site 0x206748 (Direct.PrepMap.add32 0xc1) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20674a : Site 0x20674a (Form.lea 0x48 0 (.base 7 (.d8 2))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20674e : Site 0x20674e (Form.add8 0x48 0xc7 3) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206752 : Site 0x206752 (Form.cmp64 0x48 0xd7) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206755 : Site 0x206755 (Form.jcc 2 0xe2) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206757 : Site 0x206757 (Direct.PrepMap.cmpReg32X 0x44 0xd8) :=
  ⟨PrepMap.cmpReg32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20675a : Site 0x20675a (Form.jcc 3 0xc) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20675c : Site 0x20675c (Form.move32 0xc0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206763 : Site 0x206763 (Direct.PrepPci.shl32 0xe0 8) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206766 : Site 0x206766 (Direct.PrepMap.add32 0xc1) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206768 : Site 0x206768 (Direct.PrepMap.cmpImm32 0xf9 0x10000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20676e : Site 0x20676e (Form.jcc 2 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206770 : Site 0x206770 (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206772 : Site 0x206772 (Form.shr32 0xe8 0x10) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206775 : Site 0x206775 (Direct.ProcRecovery.movzx16 0xc9) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206778 : Site 0x206778 (Direct.PrepMap.add32 0xc1) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20677a : Site 0x20677a (Direct.PrepMap.cmpImm32 0xf9 0xffff) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206780 : Site 0x206780 (Form.jcc 7 0xee) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206782 : Site 0x206782 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206784 : Site 0x206784 (Direct.PrepMap.cmpImm32 0xf9 0xffff) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20678a : Site 0x20678a (Form.setByte 4 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20678d : Site 0x20678d (Form.jmp32 0xffffff53) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
