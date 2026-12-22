import Kernel.Proofs.RunGuardPhysicalReapTables
import Kernel.Proofs.VisitWriteFreshLocalBody
import Kernel.Proofs.VisitWriteFreshLocalBlock
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.SysTransitionReadTrapSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall readTrapPlanXKS slotStores_dma slotStores_nic)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem readRepliedLocal (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 0) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => VisitRead.routedRead o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
      rintro l h ⟨span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
      have hd0 : SlotModel.SysTransition.Handler y 0 0x200cae x := by
        rw [nr] at hd
        exact hd
      obtain ⟨ready,seg,callR,stk,res,fs,arg,code,_⟩ :=
        readEntry call entry.src pre ent hist rd kc fresh hd0 mt
      obtain ⟨nb,_,path⟩ := readTrapPlanXKS (C := i ≠ 0) (sig := sig) (j := l)
        call.env ready seg id callR stk res fs arg (by decide) code
      have phys := bodyPlan entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd0 mt path
        slotStores_dma (slotStores_nic entry.here.boot.1)
      refine ⟨nb,phys.weaken ?_⟩
      rintro t c ⟨body,secure,mx,post,cs⟩
      refine ⟨readFinish entry.src call pre ent hist rd kc kp dk fresh hd0 mt body secure mx post cs,
        (VisitWrite.dispatchFilter ent fresh hd0 mt).trans ?_⟩
      refine (RunGuardCold.Fresh.freshFrame post).mono ?_
      intro q hq
      refine ⟨ReapTables.filterInput hq,fresh_untouched (.inr (.inl ?_))⟩
      unfold Window at hq
      omega)
  exact ⟨c0+183+m,by omega,plan.history.weaken fun out => out.2⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
