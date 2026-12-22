import Kernel.Proofs.VisitWriteFresh
import Kernel.Proofs.VisitWriteFreshLocalAnswer
import Kernel.Proofs.SysTransitionWriteParkTypedServiceAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem repliedLocal (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 1) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  have hw : valid w := entry.here.boot.1
  obtain ⟨c0,plan1⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => routedWrite o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable plan1.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have hd1 : SysTransition.Handler y 1 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨ready,seg,wsrc,code⟩ := writeEntry call entry.src pre ent hist rd kc fresh hd1 mt
    obtain ⟨nb,_,path⟩ := SysTransition.writeTrapPlanSK (C := i ≠ 0) (sig := sig) (k := l)
      call.env hw id wsrc ready seg code
    have body := VisitRead.bodyPlan entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd1 mt path
      (fun _ _ hp => SysTransition.PoolLog.not_dma hp)
      (fun _ _ hp => SysTransition.PoolLog.not_nic hw hp)
    refine ⟨nb,body.weaken ?_⟩
    rintro l2 c ⟨ticks,secure,mx,res2,kc2⟩
    refine ⟨finishOf entry.src call pre ent hist rd kc kp dk fresh hd1 mt ticks secure mx
      res2 (fun _ out => writeDone rfl wsrc out) kc2,?_⟩
    apply (dispatchFilter ent fresh hd1 mt).trans
    apply (SysTransition.writeFilterFrame wsrc res2).mono
    intro q hq
    unfold Window at hq
    exact ⟨hq.1,by omega⟩)
  refine ⟨c0+183+m,by omega,plan.history.weaken ?_⟩
  rintro l c ⟨_,lo,r⟩
  exact ⟨lo,r⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
