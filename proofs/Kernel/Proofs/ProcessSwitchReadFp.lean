import Kernel.Proofs.VisitReadFreshLocal
import Kernel.Proofs.ProcessSwitchEntryFp
import Kernel.Proofs.ProcessSwitchStepFp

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

theorem readRepliedFp (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 0) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        ProcessSwitch.Simd (traceWith e sig b j) c) := by
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => VisitRead.routedRead o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
      ProcessSwitch.Simd (traceWith e sig b j) c) (by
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
      exact ⟨readFinish entry.src call pre ent hist rd kc kp dk fresh hd0 mt body secure mx post cs,
        secure.fold (fun _ t => ProcessSwitch.Simd (traceWith e sig b j) t)
          (ProcessSwitch.entryFp call pre hist) fun _ _ _ _ prev _ hit => prev.trans hit.simd⟩)
  exact ⟨c0+183+m,by omega,plan.history.weaken fun out => out.2⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
