import Kernel.Proofs.UserFaultCleanupRestore
import Kernel.Proofs.UserFaultCleanupFields
import Kernel.Proofs.UserMapRunMatched

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr current_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {s i : Fin 16} {a : Addr} {y : View}

theorem unmapPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (field : s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanupStep w e sig) (2 + if s = i then 131099 else 131096) k b
      (fun _ c => Unmapped w e s i a b c) := by
  have cert := exit_call (x := view b) (i := i) pc sp ha bx
  have plan := sel.follow (k := k) (sig := sig) he (.ofSlot cert) (.refl _) fun _ h => h.tables ha
  refine (plan.map (Q := CleanupStep w e sig) fun _ _ _ _ _ h => CleanupStep.trap h).bind
    (m := if s = i then 131099 else 131096) ?_
  rintro j c ⟨after,_,data,cache,y,call,mt⟩
  have arg := call.caller ha paging (sel.image.slots i) (fun hit => field ((current_iff cur i).mp hit))
  have unmap := after.unmap_call (sig := sig) (k := j) he mt arg (call.slotWord ha cur)
  apply (unmap.map (Q := CleanupStep w e sig) fun _ _ _ _ _ ev => Or.inl ev).weaken
  rintro _ d ⟨sc,_,data',cache',r⟩
  exact Unmapped.returned ha call mt.ordinary data cache sc data' cache' r.post

def cleanupCost (m : Ram) (s i : Fin 16) : Nat :=
  (2 + if s = i then 131099 else 131096) + (ownerCost m i + 2 + if s = i then 5 else 0)

theorem cleanupPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (idx : b.cpu.GPR[15] = bump i.val)
    (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (field : s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanupStep w e sig) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c) := by
  exact (unmapPlan he sel pc sp ha bx paging cur field).bind
    fun h => h.continuePlan he ha paging (current_iff cur i) idx

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
