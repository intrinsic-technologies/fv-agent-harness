import Kernel.Proofs.ProcessSwitchServiceNetRxHit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.DwordCompare (eio)
open Direct.SlotModel.NetRun.Rx (again)
open Direct.RunService (phaseHit Counters)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.RunGuardCold.Cost (bindVariable)
open ProcessSwitch.ServiceNet (kernelSlot prefixSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l h n : Nat} {ip p : Addr} {x y : View}

theorem rxAfterBytes (handler : KernelHandler w e sig)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j))
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (mt : Matches x (view a)) (data : DataKept c a)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu)
    (probe : RxProbe w e sig b h x i a l d) (counts : Counters x.ram h)
    (route : RxRouteState e sig b j l d)
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (miss : ¬ ProcessView.Buffer (traceWith e sig b j) 0 x.regs[6].toNat x.regs[2].toNat p) :
    ∃ n, Resume.PlanCost e sig (RxKeepByte p (RxAfterTick w e sig b j h x)) (n+22) l d
      (RxAfter w e sig b j h x l d) := by
  obtain ⟨net,saved,bx,stride⟩ := rxEntrySaved fresh hd perm
  let T := RxKeepByte p (RxAfterTick w e sig b j h x)
  have hw := probe.selected.ready.world
  have before := data.trans probe.data
  by_cases hit : phaseHit h ((view d).regs[1].setWidth 32)
  · obtain ⟨pkt,live,n,body⟩ :=
      rxHitBytes handler ent up atD fresh hd mt net dest size probe counts route hit reg miss
    refine ⟨38+n,(body.history.map (Q := T) fun _ _ _ _ _ step =>
      ⟨.inr ⟨pkt,live,step.1⟩,step.2⟩).bind (m := 22) ?_⟩
    rintro u v ⟨span,_,fin⟩
    have path := span.map (Q := RxHitTick w e sig b j h pkt live x) fun _ _ _ _ _ step => step.1
    have selected := fin.selected probe path
    have reply := fin.replyLeaf handler probe.saved saved bx stride
    refine (reply.history.map (Q := T) fun _ _ _ _ _ step =>
      ⟨.inl step,kernelSlot hw step.1.1.kernel 0 p reg⟩).weaken ?_
    rintro s f ⟨_,len,tail,rd,kd,kp,dk,t,atS,ram,mf⟩
    have sel := rxReplySelected selected tail rd kd kp dk ram mf
    have res := rxReplyResident hw fin.resident tail (.refl _) ram mf
    obtain ⟨keep,answer⟩ := rxHitScheduled (c := v) atD fresh hd saved fin.frame sel
      (before.trans (fin.data.trans dk)) atS ram mf
    exact ⟨keep,_,answer,.inr ⟨hit,res,pkt,live,u,v,path,fin,rfl,tail,len⟩⟩
  · have reply := probe.missLeaf handler hit saved bx stride
    refine ⟨7,(reply.history.map (Q := T) fun _ _ _ _ _ step =>
      ⟨.inl step,kernelSlot hw step.1.1.kernel 0 p reg⟩).weaken ?_⟩
    rintro s f ⟨_,len,path,rd,kd,kp,dk,t,atS,ram,mf⟩
    have ordinary := path.map (Q := RxOrdinary w e sig) fun _ _ _ _ _ step => rxLeafOrdinary step
    have sel := probe.missSelected ordinary rd kd kp dk ram mf
    have keep := (rxMissFrames atD fresh hd ram mf).1
    have answer := rxMissScheduled atD saved sel (before.trans dk) atS ram mf keep
    have out := rxReplyResident hw (probe.resident counts) path
      (fun _ hp => (probe.stackFrame _ (RunService.counter_input hp)).symm) ram mf
    exact ⟨keep,again,answer,.inl ⟨hit,rfl,out,path,len⟩⟩

theorem rxOnlineBytes (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (dispatch : RxDispatch w e sig b j ip i a)
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (mt : Matches x (view a)) (data : DataKept c a)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu)
    (on : ¬ StackOnly.HighCert.offline x)
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (miss : ¬ ProcessView.Buffer (traceWith e sig b j) 0 x.regs[6].toNat x.regs[2].toNat p) :
    ∃ m, Resume.PlanCost e sig (RxKeepByte p (RxOnlineTick w e sig b j x)) (19+m) i a
      (RxOnlineExit w e sig b j x i a) := by
  have hb := ent.here.boot
  have handler : KernelHandler w e sig := kernelHandler call.env
  obtain ⟨up,live,route⟩ :=
    rxPrefixRoute ent call svc nr cut dispatch.prefixPath dispatch.selected mt on
  have saved : SysTransition.number x = 35 :=
    (hd.saved_number fresh.toCaller).trans ((fresh.user _ atD.origin.regs).1.trans nr)
  obtain ⟨h,probe⟩ := rxProbeTyped handler dispatch.selected dispatch.dma mt ⟨hd.pc,saved⟩
    (rxEntrySaved fresh hd perm).1 on live
  have pre := dispatch.held.plan hb dispatch.actual dispatch.covered dispatch.device
    dispatch.registration probe.history (fun _ s => (RxProbeTick.progress s hb.1).guarded)
  let T := RxKeepByte p (RxOnlineTick w e sig b j x)
  refine bindVariable (pre.map (Q := T) fun _ _ _ _ _ tick =>
    ⟨.inl ⟨tick.1,tick.2.1⟩,probeByte hb.1 reg tick.1⟩) ?_
  rintro l d ⟨⟨path,lo,counts,observed⟩,_,_,_,held⟩
  have now := route.through hb.1 path (fun _ _ _ _ s => RxProbeTick.progress s hb.1)
  obtain ⟨m,tail⟩ := rxAfterBytes handler ent up atD fresh hd perm mt data dest size observed counts now reg miss
  exact ⟨m+22,(tail.map (Q := T) fun _ _ _ _ _ step => ⟨.inr ⟨h,step.1⟩,step.2⟩).weaken
    fun post => ⟨h,l,d,path,lo,counts,observed,now,held,post⟩⟩

theorem rxCallBytes (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (miss : ¬ ProcessView.Buffer (traceWith e sig b j) 0
      (regRdi (traceWith e sig b j).cpu).toNat (regRsi (traceWith e sig b j).cpu).toNat p) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RxKeepByte p (RxCallTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (RxCallExit w e sig b j ip) := by
  obtain ⟨cost,len,first⟩ := rxDispatchPlan ent call svc nr
  let T := RxKeepByte p (RxCallTick w e sig b j)
  let R := RxCallExit w e sig b j ip
  suffices ∃ m, Resume.PlanCost e sig T (cost+m) (j+1) (traceWith e sig b (j+1)) R by
    obtain ⟨m,plan⟩ := this
    exact ⟨cost+m,by omega,plan⟩
  refine bindVariable (first.history.map (Q := T) fun _ _ _ _ _ tick =>
    ⟨.inl tick,prefixSlot ent.here.boot.1 tick.1 0 p reg⟩) ?_
  rintro i a ⟨path,lo,dispatch⟩
  obtain ⟨k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩ := dispatch.entry
  have low : j+1+195 ≤ i := by omega
  by_cases down : StackOnly.HighCert.offline x
  · have plan := rxDownPlan ent.here.boot (kernelHandler call.env) dispatch atD fresh hd perm mt dk down
    refine ⟨22,(plan.history.map (Q := T) fun _ _ _ _ _ step =>
      ⟨.inr (.inl step),kernelSlot ent.here.boot.1 step.1.1.1.kernel 0 p reg⟩).weaken ?_⟩
    rintro s f ⟨tail,bound,out⟩
    exact ⟨out.actual,out.covered,out.frame,⟨eio,out.answer⟩,i,a,path,low,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,.inl ⟨down,tail,bound,out⟩⟩
  · obtain ⟨m,plan⟩ := rxOnlineBytes ent call svc nr cut dispatch atD fresh hd perm mt dk dest size down reg
      (by rw [dest,size]; exact miss)
    refine ⟨19+m,(plan.history.map (Q := T) fun _ _ _ _ _ step =>
      ⟨.inr (.inr ⟨x,step.1⟩),step.2⟩).weaken ?_⟩
    rintro s f ⟨span,_,h,l,d,steps,bound,counts,probe,route,held,post⟩
    have tail := span.map (Q := RxOnlineTick w e sig b j x) fun _ _ _ _ _ s => s.1
    obtain ⟨cov,actual,_⟩ := tail.traced dispatch.actual dispatch.covered
    obtain ⟨r,reply,_⟩ := post.2
    exact ⟨actual,cov,post.1,⟨r,reply⟩,i,a,path,low,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,
      .inr ⟨down,tail,h,l,d,steps,bound,counts,probe,route,held,post,
        post.counters dispatch mt down counts probe⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
