import Kernel.Proofs.NetRunDestroyStack
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.Destroy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {x : View} {a pc : Addr} {d : BitVec 8} {n : Nat} {Q : View → Prop}

def cleared (c : DestroyCommand) (a : Addr) (m : Ram) :=
  ((patches c).drop 2).foldr (Patch.write a) m

theorem ip20a05b : Site 0x20a05b (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a063 : Site 0x20a063 (Form.storeImm 0x48 (.base 5 (.d8 0xf8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a06b : Site 0x20a06b (Form.storeImm 0x48 (.base 5 (.d8 0xf0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a073 : Site 0x20a073 (Form.storeImm 0x48 (.base 5 (.d8 0xe8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a07b : Site 0x20a07b (Form.storeImm 0x48 (.base 5 (.d8 0xe0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a083 : Site 0x20a083 (Form.storeImm 0x48 (.base 5 (.d8 0xd8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a08b : Site 0x20a08b (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a093 : Site 0x20a093 (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0c1 : Site 0x20a0c1 (Form.storeImm 0x48 (.base 5 (.d8 0xf8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0c9 : Site 0x20a0c9 (Form.storeImm 0x48 (.base 5 (.d8 0xf3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0d1 : Site 0x20a0d1 (Form.storeImm 0x48 (.base 5 (.d8 0xeb)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0d9 : Site 0x20a0d9 (Form.storeImm 0x48 (.base 5 (.d8 0xe3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0e1 : Site 0x20a0e1 (Form.storeImm 0x48 (.base 5 (.d8 0xdb)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0e9 : Site 0x20a0e9 (Form.storeImm 0x48 (.base 5 (.d8 0xd3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0f1 : Site 0x20a0f1 (Form.storeImm 0x48 (.base 5 (.d8 0xcb)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0f9 : Site 0x20a0f9 (Form.storeImm 0x48 (.base 5 (.d8 0xc3)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
