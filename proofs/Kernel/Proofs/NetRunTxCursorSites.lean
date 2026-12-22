import Kernel.Proofs.NetRunPhaseSites
import Kernel.Proofs.UserMapRunSlotVaSites
import Kernel.Proofs.RoleLoaderStore
import Kernel.Proofs.ProcRecoveryRegs

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def RoleLoader.store16 (r : BitVec 3) (am : AddrMode) : Form :=
  {Direct.RoleLoader.store16 r am with
    guard := fun x => Inside Workspace (x.ea am (3+am.tail.length)) 2}

slot_rule RoleLoader.store16_ok
slot_rule RoleLoader.store16_local
slot_rule ProcRecovery.movzx16_ok

namespace NetRun.Send
theorem ip20953d : Site 0x20953d (Form.read8 0 (.rip 0x4214a2)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209544 : Site 0x209544 (Direct.PrepPci.shl32 0xe0 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209565 : Site 0x209565 (Direct.FsRecovery.Form16.read16 1 (.rip 0x42147a)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20956c : Site 0x20956c (Direct.PrepMemory.andImm32 0xe1 0x100) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209572 : Site 0x209572 (Direct.PrepPci.shl32 0xe1 16) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209575 : Site 0x209575 (Direct.PrepPci.or32 0xd9) :=
  ⟨PrepPci.or32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209583 : Site 0x209583 (Direct.FsRecovery.Form16.read16 0 (.rip 0x42145c)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20958a : Site 0x20958a (Form.inc32 0xc0) :=
  ⟨Form.inc32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20958c : Site 0x20958c (RoleLoader.store16 0 (.rip 0x421453)) :=
  ⟨RoleLoader.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    RoleLoader.store16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209593 : Site 0x209593 (Direct.ProcRecovery.movzx16 0xc0) :=
  ⟨ProcRecovery.movzx16_ok _ rfl,
    Direct.ProcRecovery.movzx16_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209596 : Site 0x209596 (Form.imm32 0xb9 0xa8001040) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20959d : Site 0x20959d (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

end NetRun.Send
end Kernel.Proofs.Direct.SlotModel
