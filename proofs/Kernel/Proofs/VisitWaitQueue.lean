import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitWaitQueueSpan
import Kernel.Proofs.VisitWriteQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (MayPark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem waitQueue : QueueRow (fun r _ _ _ => r = 24) MayPark := by
  intro w e sig b j i n ip entry call nr0 src
  have init := entry.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = 24 :=
    BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  obtain ⟨m,pos,base⟩ := toQueueReply init call nr
  obtain ⟨cost,plan⟩ := Cost.bindVariable base.history
    (S := fun t d => MayPark w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
      ParkLocal (traceWith e sig b) t d ∧ QueueCut e sig b t d) (by
    rintro l c ⟨path,_,result,cpu,driver,tx⟩
    have queue := (src.entry entry).quiet entry.here.boot cpu (fun s => s.toQuietCpu) driver tx
    rcases result with ⟨p,tr,mem⟩ | ⟨dev,reg,v,_,he,rep,top,ready,value,rd,kc,out⟩
    · have prior := entry.localOf path p.selected.ready.core.priv mem.endpoint mem.parent mem.saved
      obtain ⟨count,_,tail⟩ := VisitWrite.parkQueue entry call path p tr prior queue
      exact ⟨count,tail.weaken fun a => ⟨.inr a.1,a.2⟩⟩
    have cut := init.cut path
    have act := cut.actual
    subst c
    have cal := (cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩).calibrated
    have raw := VisitWrite.replyPlan (l := l) (sig := sig) he rep top ready value rd kc
    have tail := leafPlan (H := VisitInvariant) cut.boot cut.covered dev reg cut.balance cal cut.held
      (fun _ edge hit => Leaf.preserve cut.boot edge hit) raw
    refine ⟨14,tail.history.weaken ?_⟩
    rintro t d ⟨sp,_,reply⟩
    obtain ⟨⟨r,ans⟩,tr,mem⟩ := out reply
    obtain ⟨log,_,_,_,_,_,_,_,tram,mt⟩ := reply
    exact ⟨.inl ⟨r,ans⟩,tr,entry.localOf (path.trans sp) ans.selected.ready.core.priv
      mem.endpoint mem.parent mem.saved,VisitWrite.replyQueue cut.boot queue log tram mt⟩)
  exact ⟨m+cost,by omega,plan⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
