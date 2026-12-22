import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.EgressRunSlot
import X86Proofs.Instructions.Xor.Generated.R8.Step

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.xor_r8_r8_step
slot_rule PrepPci.testEax_ok

namespace NetRun.Rx

def xorBytes (m : UInt8) : Form :=
  Direct.PrepParams.byteAlu [0x30,m] (gprNumber 0 0 (modrmRm m)) 1 fun x q =>
    xorSpec (oracleBit q) ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 8)

theorem xorBytes_ok (m : UInt8) (hm : modrmMod m = 3)
    (hs : (modrmReg m).toNat < 4) (hd : (modrmRm m).toNat < 4) : Verified (xorBytes m) := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.xor_r8_r8_step s h m hm hs hd hc lo

theorem ip209702 : Site 0x209702 (Direct.FsRecovery.Form16.read16 0 (.rip 0x4212df)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209709 : Site 0x209709 (Direct.PrepCert.Form.extendByte 0xc8) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.extendByte_raw _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20970c : Site 0x20970c (Direct.PrepPci.shl32 0xe1 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209715 : Site 0x209715 (Direct.PrepPci.testEax 0x100) :=
  ⟨PrepPci.testEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20971a : Site 0x20971a (Direct.PrepCert.Form.setByte 4 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20971d : Site 0x20971d (Direct.FsRecovery.Inode.shr32 0xe9 24) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209720 : Site 0x209720 (Direct.PrepMap.and32Imm8 0xe1 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209723 : Site 0x209723 (xorBytes 0xc1) :=
  ⟨xorBytes_ok _ rfl (by decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209725 : Site 0x209725 (Form.signed32 0x48 0xc0 0xfffffff5) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20972c : Site 0x20972c (Form.jcc32 5 0x15d) :=
  ⟨Form.jcc32_ok _ _,
    Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209732 : Site 0x209732 (Form.imm32X 0x41 0xbd 0x1605000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209738 : Site 0x209738 (Form.read8 0 (.rip 0x4212a9)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20973f : Site 0x20973f (Form.move32 0xc1) :=
  ⟨Form.move32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209741 : Site 0x209741 (Direct.PrepPci.shl32 0xe1 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end NetRun.Rx
end Kernel.Proofs.Direct.SlotModel
