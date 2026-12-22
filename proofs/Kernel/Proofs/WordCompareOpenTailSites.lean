import Kernel.Proofs.WordCompareOpenOfile
import Kernel.Proofs.ColdGuardSlotFcntlWord
import Kernel.Proofs.EntryRestoreNicWaitSites
import Kernel.Proofs.RandomRunMask
import Kernel.Proofs.UserMapRunSlotRegs

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

slot_rule PrepMap.cmpImm32_ok
slot_rule EntryRestore.Nic.Wait.mask_ok

namespace FsRun.Open

def andBL : Form :=
  Direct.PrepParams.byteAlu [0x80,0xe3,1] 3 1 fun x q =>
    andSpec (oracleBit q) (x.regs[3].setWidth 8) 1

theorem andBL_ok : Verified andBL := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_r8_imm8_step s h 0xe3 1 rfl rfl (by decide) hc lo

theorem ip203e75 : Site 0x203e75 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e78 : Site 0x203e78 (Form.jcc 8 0x54) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e7a : Site 0x203e7a (Direct.UserMap.test32Imm32 0xc3 0x200) :=
  ⟨UserMap.test32Imm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e80 : Site 0x203e80 (Form.jcc 4 0x2a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e82 : Site 0x203e82 (Direct.PrepMap.test32X 0x45 0xed) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e85 : Site 0x203e85 (Form.jcc 5 0x25) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e87 : Site 0x203e87 (Form.lea 0x49 1 (.sib 12 none 0 (.d32 0x222af0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e8f : Site 0x203e8f (Form.imm32 0xba 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e94 : Site 0x203e94 (Direct.EntryRestore.Nic.Wait.mask 2 (.base 1 .none)) :=
  ⟨EntryRestore.Nic.Wait.mask_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.EntryRestore.Nic.Wait.mask_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip203e96 : Site 0x203e96 (Direct.PrepMap.cmpImm32 0xfa 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e9c : Site 0x203e9c (Form.jcc 4 0xe) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e9e : Site 0x203e9e (Direct.PrepCert.Form.move32X 0x44 0xff) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203ea1 : Site 0x203ea1 (Form.move 0x49 0xc7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ea4 : Site 0x203ea4 (Form.call 0xfffff3c7) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ea9 : Site 0x203ea9 (Form.move 0x4c 0xf8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203eac : Site 0x203eac (Form.inc32 0xc0) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203eae : Site 0x203eae (Form.load64 0x48 1 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203eb2 : Site 0x203eb2 (Fcntl.store16X 0x41 0 (.sib 14 (some 1) 2 (.d32 0x308))) :=
  ⟨Fcntl.store16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Fcntl.store16X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip203ebb : Site 0x203ebb (Direct.FsRecovery.Inode.shr32 0xeb 0x13) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203ebe : Site 0x203ebe andBL :=
  ⟨andBL_ok,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203ec1 : Site 0x203ec1 (Form.store8X 0x41 3 (.sib 14 (some 1) 2 (.d32 0x30a))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ec9 : Site 0x203ec9 (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ecc : Site 0x203ecc (Form.jmp8 0x30) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ece : Site 0x203ece (Direct.PrepMap.test32X 0x45 0xed) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203ed1 : Site 0x203ed1 (Form.jcc 4 0x2b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ed3 : Site 0x203ed3 (Form.storeImm32 0x41 (.sib 12 none 0 (.d32 0x222afc)) 0) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203edf : Site 0x203edf (Direct.PrepCert.Form.move32X 0x44 0xff) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203ee2 : Site 0x203ee2 (Form.move 0x48 0xc3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ee5 : Site 0x203ee5 (Form.call 0xfffff3f6) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203eea : Site 0x203eea (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203eed : Site 0x203eed (Form.jmp8 0xf) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203eef : Site 0x203eef (Direct.PrepCert.Form.xor32X 0x45 0xed) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203ef2 : Site 0x203ef2 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ef5 : Site 0x203ef5 (Form.move 0x4c 0xe2) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203ef8 : Site 0x203ef8 (Form.jcc32 9 0xffffff3e) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

end FsRun.Open
end Kernel.Proofs.Direct.SlotModel
