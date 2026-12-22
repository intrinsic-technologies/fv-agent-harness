import Kernel.Proofs.UserMapRunReloadPlan
import Kernel.Proofs.UserMapRunSlotUnmap
import Kernel.Proofs.UserMapRunUnmapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState} {x y z : View} {s : Fin 16} {bp ret : Addr}

open SlotModel

theorem trap_unmap_all_event (handler : Trap.Handler w e sig)
    (ready : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : Trap.Segments b) (mt : Trap.Matches x (view b)) (h : UnmapCaller s bp ret x)
    (root : current x.ram s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (ReloadEvent w e sig) (unmapCost x.ram s) i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, UnmapDone s bp ret x y ∧ Trap.Matches y (view c)) := by
  have run := Trap.followWith (i := i) handler ready back seg
    (.ofSlot (SlotModel.UserMap.user_unmap_all h)) mt
  have first := run.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ p => .ofTrap p
  by_cases same : current x.ram s = true
  · rw [unmapCost,ite_eq_left same]
    rw [ite_eq_left same] at first
    refine first.bind (m := 2) ?_
    rintro k a ⟨ha,ba,sa,ka,da,ca,y,p,ma⟩
    have sp := p.sp.trans (ite_eq_left same)
    have area : Inside Direct.Inputs y.regs[4] 8 := sp.symm ▸ h.returnWord
    have rd : memLoad y.ram y.regs[4] 64 = ret := sp.symm ▸ p.fetch
    refine (trap_reload_event (i := k) handler ha ba sa ma (p.pc.trans (ite_eq_left same)) (p.root same)
      (ka.root.trans (root same)) area rd h.target).weaken ?_
    rintro _ c ⟨hc,bc,sc,kc,dc,cc,z,r,mc⟩
    exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,z,p.returned same r,mc⟩
  · rw [unmapCost,ite_eq_right same]
    rw [ite_eq_right same] at first
    refine first.weaken ?_
    rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,p,mc⟩
    exact ⟨hc,bc,sc,kc,dc,cc,y,p.done same,mc⟩

end Kernel.Proofs.Direct.UserMap
