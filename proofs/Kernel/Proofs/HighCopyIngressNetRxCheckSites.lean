import Kernel.Proofs.NetRunPhaseSites
import Kernel.Proofs.FsRunResolveScanSites

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def testBx : Form :=
  Direct.Form.flagOp [0x66,0x85,0xdb] 1 fun x q =>
    testSpec (oracleBit q) (x.regs[3].setWidth 16) (x.regs[3].setWidth 16)

theorem testBx_ok : Verified testBx := by
  apply Form.flagOp_ok
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.test_r16_r16_step s h 0xdb rfl hc lo

theorem ip209756 : Site 0x209756 (Form.compare8 0x49 0xfe 0x1f) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20975a : Site 0x20975a (Form.jcc32 7 0x9d) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209760 : Site 0x209760 testBx :=
  ⟨testBx_ok,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209763 : Site 0x209763 (Form.jcc32 4 0x94) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209769 : Site 0x209769 (Direct.PrepMap.lea32X 0x44 0 (.sib 1 (some 3) 0 .none)) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20976d : Site 0x20976d (Direct.PrepMap.cmpImm32X 0x41 0xf8 0x801) :=
  ⟨PrepMap.cmpImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209774 : Site 0x209774 (Form.jcc32 3 0x83) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20977a : Site 0x20977a (Form.store64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20977e : Site 0x20977e (Form.store64 0x48 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209782 : Site 0x209782 (Form.store64 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209786 : Site 0x209786 (Direct.PrepPci.shl32 0xe0 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
