import Kernel.Proofs.UserCopyCallerWaitFresh
import Kernel.Proofs.UserCopyCallerFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open EgressRun (TxIndices)
open RunService (DriverWord GuardedCpu)
open SlotModel.SysTransition (IssuedCall OutsideCall waitActual)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

theorem toQueueReplyChecked (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 24) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (QueueReply w e sig b j i) (j+1)
      (traceWith e sig b (j+1)) := by
  have hw := entry.here.boot.1
  obtain ⟨cost,front⟩ := CopyGuard.entryPlan entry call (cost := 185) (by rw [nr]; decide)
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history (S := QueueReply w e sig b j i) (by
    rintro l h ⟨whole,lo,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
    have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := by
      rw [nr] at hd
      exact hd
    have initial := (pre.map (Q := GuardedCpu w e sig)
      fun _ _ _ _ _ s => s.guarded hw).trans
      (hist.map fun _ _ _ _ _ s => (Altered.Step.ofAvoid s kept_roles).guarded hw)
    have before : Frame (fun p => Inputs p ∧ OutsideCall i p)
        (traceWith e sig b (j+1)).cpu.external h.cpu.external := by
      have ah := toEntry fresh hd24 mt
      exact fun q hq => (ah q hq).trans ((ent.frame q hq.1).trans (call.call.frame q hq.1).symm)
    have p := handler entry call pre ent hist rd kc kp fresh hd24 mt
    have cut := entry.cut span
    obtain ⟨m,_,body⟩ := p.bodyChecked entry cut active ent kp hm req
    refine ⟨m,body.history.weaken ?_⟩
    rintro t c ⟨full,_,⟨C,path⟩,long,post⟩
    have sp := full.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
    have result := atReply entry call nr pre ent hist rd kc kp dk fresh hd24 mt p cut
      (entry.cut (span.trans sp)) path (by omega) post
    have reply := retainReply ent fresh hd24 mt path post.1.2 result
    have cpu := initial.trans (path.map fun _ _ _ _ _ hit => hit.paired.1.tick.2.2.2.2.1)
    obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,_,stable⟩ := post.1.2
    have mid := waitActual hw (.inl rfl) done sh stable
    have fr : Frame (Far i h.cpu.external) (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
      (before.mono fun _ hp => ⟨hp.1,hp.2.1⟩).trans (mid.mono fun _ hp => hp.2.2)
    exact ⟨reply,cpu,fr.mono fun _ hp => far_driver hp,fr.mono fun _ hp => farTxIndices hp⟩)
  exact ⟨cost+185+m,by omega,plan⟩

open Assembly.Slice (MayPark)

theorem _root_.Kernel.Proofs.Direct.CopyGuard.waitQueue : CopyGuard.QueueRow (fun r _ _ _ => r = 24) MayPark := by
  intro w e sig b j i n ip entry call nr0 src
  have init := entry.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = 24 :=
    BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  obtain ⟨m,pos,base⟩ := toQueueReplyChecked init call nr
  obtain ⟨cost,plan⟩ := Cost.bindVariable base.history
    (S := fun t d => MayPark w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
      ParkLocal (traceWith e sig b) t d ∧ QueueCut e sig b t d) (by
    rintro l c ⟨whole,_,result,cpu,driver,tx⟩
    have path := whole.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
    have queue := (src.entry entry).quiet entry.here.boot cpu (fun s => s.toQuietCpu) driver tx
    rcases result with ⟨p,tr,mem⟩ | ⟨dev,reg,v,_,he,rep,top,ready,value,rd,kc,out⟩
    · have prior := entry.localOf path p.selected.ready.core.priv mem.endpoint mem.parent mem.saved
      obtain ⟨count,_,tail⟩ := VisitWrite.parkQueueChecked entry call path p tr prior queue
      exact ⟨count,tail.weaken fun a => ⟨.inr a.1,a.2⟩⟩
    have cut := init.cut path
    have act := cut.actual
    subst c
    have raw := Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.replyLeafPlan
      (l := l) (sig := sig) he rep top ready value rd kc
    have tail := VisitWrite.replySuffix cut entry.src.user.cpu.ready.slot.user.cpl dev reg raw
    refine ⟨14,tail.weaken ?_⟩
    rintro t d ⟨sp,_,reply⟩
    obtain ⟨⟨r,ans⟩,tr,mem⟩ := out reply
    obtain ⟨log,_,_,_,_,_,_,_,tram,mt⟩ := reply
    exact ⟨.inl ⟨r,ans⟩,tr,entry.localOf (path.trans sp) ans.selected.ready.core.priv
      mem.endpoint mem.parent mem.saved,VisitWrite.replyQueue cut.boot queue log tram mt⟩)
  exact ⟨m+cost,by omega,plan⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
