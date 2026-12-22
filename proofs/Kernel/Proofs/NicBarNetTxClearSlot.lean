import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Clear
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {i : Nat}

theorem ip209426 : Site 0x209426 (Form.legacyStoreImm32 (.rip 0x4215a8) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem flagInside : Inside Workspace 0x62a9d8 4 :=
  ⟨by decide,by decide,fun p lo hi => .inl ⟨by simp at lo hi ⊢; omega,by simp at lo hi ⊢; omega⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Clear
