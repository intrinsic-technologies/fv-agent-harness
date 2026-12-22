import Kernel.Proofs.FamilyVmPhysMapSteps
import Kernel.Proofs.NicAdminMacTrackSlot
import Kernel.Proofs.RoleLoaderExecInodeAnnot
import Kernel.Proofs.RoleLoaderExecInodePhys

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n : Nat} {x : View} {Q : View → Prop}

theorem FTrackLS.tameS (h : FTrackLS w C D J K n x Q) : ATrackS w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site skip rx mx eq g st _ ih =>
    exact .issue site eq g st ⟨tame_of_logged skip mx,.inl rx⟩ ih
  | memory site pub _ slot svc skip rx mx eq g log st _ ih =>
    exact .memory site pub slot svc eq g log st ⟨tame_of_logged skip mx,.inl rx⟩ ih

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def MapRouteS (w : InitialWorld) (i : Fin 16) (D K : Addr → Prop) : Prop :=
  ∀ {va sp ret : Addr} {x : View}, MapCaller i va sp ret x →
    (memLoad x.ram (pte i va) 64 = 0 → ∀ j, j < 4096 →
      SlotModel.UserCopy.Bulk.slotStores true i (frameBase i va + bump j) 0) →
    SlotModel.HighCert.FTrackLS w (i ≠ 0) D (SlotModel.UserCopy.Bulk.slotStores true i) K
      (mapCost x.ram i va) x (MapPost i va sp ret x)

theorem mapRoutePhysS {w : InitialWorld} {i : Fin 16} {D : Addr → Prop} (hw : valid w) :
    MapRouteS w i D SlotModel.HighCert.physKeep :=
  fun h log => SlotModel.HighCert.FTrackLS.mapPagePhys hw h log

end Kernel.Proofs.Direct.ProcRecovery.Load
