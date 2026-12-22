import Kernel.Proofs.HighCopyIngressNetRxFilterSites
import Kernel.Proofs.SysCallTxCompleteForms
import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.NicBarArithmetic
import Kernel.Proofs.ImmediateFamilyRules

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

def addPool : Form :=
  Direct.Form.alu (0x81 :: 0xc1 :: immBytes 32 0x1610000) 1 0 fun x _ =>
    addSpec (x.regs[1].setWidth 32) 0x1610000#32

theorem addPool_ok : Verified addPool := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_imm32_step s h 0xc1 0x1610000 rfl rfl hc lo

theorem phaseOr_ok : Verified (Direct.NicBar.orByte 0x40 0xce 0x3c) := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.or_r8_imm8_rex_step s h 0x40 0xce 0x3c
    (by unfold RexPrefix; decide) rfl rfl hc lo

theorem ip209817 : Site 0x209817 (TxComplete.incMem16 (.rip 0x4211ca)) :=
  ⟨TxComplete.incMem16_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    TxComplete.incMem16_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20981e : Site 0x20981e (Direct.PrepCert.Form.move32X 0x44 0xf1) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209821 : Site 0x209821 (Direct.PrepPci.shl32 0xe1 11) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209824 : Site 0x209824 addPool :=
  ⟨addPool_ok,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20982a : Site 0x20982a (Form.read8 2 (.rip 0x4211b9)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209831 : Site 0x209831 (Direct.PrepPci.shl32 0xe2 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20985b : Site 0x20985b (Direct.FsRecovery.Form16.read16 1 (.rip 0x421188)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209862 : Site 0x209862 (Direct.UserMap.test32Imm32 0xc1 0x100) :=
  ⟨UserMap.test32Imm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209868 : Site 0x209868 (Direct.PrepCert.Form.setByteX 0x40 4 0xc6) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20986c : Site 0x20986c (Direct.NicBar.orByte 0x40 0xce 0x3c) :=
  ⟨phaseOr_ok,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209878 : Site 0x209878 (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20987a : Site 0x20987a (RoleLoader.store16 1 (.rip 0x421169)) :=
  ⟨RoleLoader.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    RoleLoader.store16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209881 : Site 0x209881 (Direct.FsRecovery.Form16.read16 1 (.rip 0x421162)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209888 : Site 0x209888 (Form.imm32 0xba 0xa8001044) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
