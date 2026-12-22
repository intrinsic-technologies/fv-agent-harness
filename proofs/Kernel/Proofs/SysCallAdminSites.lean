import Kernel.Proofs.SlotModelForms
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.UserMapRunSlotVaSites
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.FamilyVectorsPollSites
import Kernel.Proofs.ColdGuardSlotFcntlBytes
import Kernel.Proofs.NicAdminRequestSites

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem andAlFe_ok : Verified (Direct.EntryRestore.Nic.andAl 0xfe) := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_al_imm8_step s h 0xfe hc lo

theorem ip209d70 : Site 0x209d70 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d71 : Site 0x209d71 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d74 : Site 0x209d74 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209d76 : Site 0x209d76 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209d78 : Site 0x209d78 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209d7a : Site 0x209d7a (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209d7c : Site 0x209d7c (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d7d : Site 0x209d7d (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209d81 : Site 0x209d81 (Form.move32X 0x41 0xce) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d84 : Site 0x209d84 (Form.move 0x49 0xd7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d87 : Site 0x209d87 (Form.move 0x49 0xf4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d8a : Site 0x209d8a (Form.imm32 0xbe 0x1601000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d8f : Site 0x209d8f (FsRecovery.Form16.read16 0 (.rip 0x420c4a)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d96 : Site 0x209d96 (Form.move32X 0x41 0xc5) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d99 : Site 0x209d99 (Form.imm83 .band (.rex 0x41) 0xe5 0x1f) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d9d : Site 0x209d9d (Form.xor32 0xdb) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209d9f : Site 0x209d9f (PrepPci.testAl 0x20) :=
  ⟨PrepPci.testAl_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209da1 : Site 0x209da1 (Form.setByte 4 0xc3) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209da4 : Site 0x209da4 (FsRun.Fcntl.store16X 0x44 5 (.base 7 .none)) :=
  ⟨FsRun.Fcntl.store16X_ok _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRun.Fcntl.store16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209da8 : Site 0x209da8 (Form.read8 0 (.base 7 (.d8 3))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209dac : Site 0x209dac (Direct.EntryRestore.Nic.andAl 0xfe) :=
  ⟨andAlFe_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩
theorem ip209dae : Site 0x209dae (Form.add32 0xd8) :=
  ⟨Form.add32_ok _ rfl, Form.add32_local _, by decide +kernel, by intro s t; rfl⟩
theorem ip209db0 : Site 0x209db0 (Form.store8 0 (.base 7 (.d8 3))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.store8_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209db3 : Site 0x209db3 (Form.move32X 0x44 0xe8) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩
theorem ip209db6 : Site 0x209db6 (PrepPci.shl32 0xe0 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
