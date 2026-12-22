import Kernel.Proofs.UserMapRunCaller
import Kernel.Proofs.UserMapRunSelectedUnmap
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {i s : Fin 16} {m : Ram} {b : PlatformState}

theorem index_test : ∀ i s : Fin 16,
    (i.val.toUInt32.toBitVec == (bump s.val).setWidth 32) = true ↔ i = s :=
  by decide +kernel

theorem current_iff (cur : ramReadU32 m KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32)
    (s : Fin 16) : current m s = true ↔ i = s := by
  rw [current,SlotModel.SysTransition.current_load,cur,index_test]

theorem active_root (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (cur : ramReadU32 m KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32)
    (hit : current m s) : b.cpu.CR3 = c6iMetalLayout.slotPml4 s :=
  root.trans (congrArg c6iMetalLayout.slotPml4 ((current_iff cur s).mp hit))

theorem active_cost (cur : ramReadU32 m KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32)
    (s : Fin 16) : unmapCost m s = if i = s then 131099 else 131096 := by
  by_cases eq : i = s
  · rw [unmapCost,ite_eq_left ((current_iff cur s).mpr eq),ite_eq_left eq]
  · rw [unmapCost,ite_eq_right (fun hit => eq ((current_iff cur s).mp hit)),ite_eq_right eq]

end Kernel.Proofs.Direct.UserMap

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (UnmapCaller active_cost active_root ReloadEvent ReturnedUnmap)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {b : PlatformState} {x : View} {s i : Fin 16} {bp ret : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem Trap.Selected.unmap_call (sel : Trap.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (mt : Trap.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Resume.PlanCost e sig (ReloadEvent w e sig) (if i = s then 131099 else 131096) k b
      (fun j c => Trap.Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  rw [← active_cost cur s,← h.cost_eq mt.ordinary]
  exact sel.unmap_all he (h.matches mt.ordinary) fun hit =>
    active_root sel.root cur (s := s) ((h.current_eq mt.ordinary) ▸ hit)

end Kernel.Proofs.Direct.SlotModel
