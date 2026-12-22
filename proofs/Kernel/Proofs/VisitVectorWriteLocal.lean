import Kernel.Proofs.VisitVectorWriteFilter
import Kernel.Proofs.VisitVectorReadEntry
import Kernel.Proofs.VisitReadFreshAccess
import Kernel.Proofs.VisitWriteFreshLocalBody
import Kernel.Proofs.VisitWriteFreshLocalBlock
import Kernel.Proofs.AssemblyLocalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem writevRepliedLocal {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}
    (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 3) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1))
      (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183)
    fun o => VectorVisit.routedWritev o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun t c => Replied w e sig b j i ip t c ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have hd3 : SysTransition.Handler y 3 0x200cae x := by rw [nr] at hd; exact hd
    have dispatch := VisitWrite.dispatchFilter ent fresh hd3 mt
    obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
      writevFreshEntry call entry.src pre ent hist rd kc fresh hd3 mt
    obtain ⟨nb,_,body⟩ := writevBodyFilter (sig := sig) (j := l)
      call.env caller env ready seg fs io code
    have physical := VisitRead.bodyPlan0 entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd3 mt
      body (fun _ _ hp => SysTransition.PoolLog.not_dma hp)
      (fun _ _ hp => SysTransition.PoolLog.not_nic entry.here.boot.1 hp)
    refine ⟨nb,physical.weaken ?_⟩
    rintro t c ⟨steps,secure,mx,out,kernel,filter⟩
    exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd3 mt
      (writevEndAt kc steps secure mx out kernel),dispatch.trans filter⟩)
  refine ⟨c0+183+m,by omega,plan.history.weaken ?_⟩
  exact fun post => ⟨post.2.1,post.2.2⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit
