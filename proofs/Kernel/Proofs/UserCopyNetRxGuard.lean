import Kernel.Proofs.UserCopyNetRxCall
import Kernel.Proofs.HighCopyIngressNetRxOnlineGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.SlotModel.DwordCompare (eio)
open Direct.NetRun (Ledger)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalEntry Transfer Leaf)
open Direct.NetRun.DeferredTx (Retained)
open Direct.RunService (GuardedCpu)
open Direct.RunIngress (PairedAll)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {ip : Addr} {o : StepObs}

variable {i : Nat} {R : Resume.Post}

theorem rxIdlePlanCopy (hb : Booted pin w e b)
    (path : Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxCallTick w e sig b j)) n i (traceWith e sig b i) R)
    (cov : CoveredPrefix e sig b i) (idle : RxIdle (traceWith e sig b i).nic.dev)
    (receiver : ∃ h, RunService.Active e sig b h [] i (traceWith e sig b i)) :
    Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxSentTick w e sig b j)) n i (traceWith e sig b i) R := by
  let H : Resume.Post := fun k u =>
    RxIdle u.nic.dev ∧ ∃ h, RunService.Active e sig b h [] k u
  refine (path.onTrace (Q := CopyGuard.WithBoundary e sig b (RxSentTick w e sig b j)) (H := H)
    rfl cov ⟨idle,receiver⟩ ?_).weaken (fun result => result.1)
  rintro k u v obs edge ⟨tick,ok⟩ atK cv ⟨old,active⟩
  obtain ⟨_,next,out⟩ := edge.actual atK cv
  subst u v obs
  have events := (RxSite.events hb.1 (RxCallTick.site tick)).passive
  obtain ⟨service,receiver'⟩ :=
    rxServiceStep (RxCallTick.device hb.1 edge tick).1 events old active
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  obtain ⟨after,no⟩ := old.edge dma edge events
  exact ⟨⟨⟨tick,(fun sent => (sent no).elim),service⟩,ok⟩,after,receiver'⟩

theorem rxEventPlanGuardCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (entry : RxDispatchCopy w e sig b j ip)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (CopyGuard.WithBoundary e sig b (RxOnlineEvent w e sig b (RxSentTick w e sig b j))) cost (j+1)
      (traceWith e sig b (j+1)) (RxCallExit w e sig b j ip) := by
  have hb := ent.here.boot
  let T := CopyGuard.WithBoundary e sig b (RxOnlineEvent w e sig b (RxSentTick w e sig b j))
  have dev := (ent.src.user.system.device.transition hb ent.tr ent.src.registered).1
  by_cases down : Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b (j+1))
  · obtain ⟨cost,len,first⟩ := entry
    refine ⟨cost+22,by omega,(first.history.map (Q := T) ?_).bind ?_⟩
    · rintro _ _ _ _ _ ⟨tick,ok⟩
      have passive := Prefix.passive (b := b) hb.1 tick.1
      exact ⟨⟨⟨⟨.inl tick,tick.2⟩,fun ev => (ev passive.1.empty).elim⟩,.inl passive.2.1.2⟩,ok⟩
    rintro i a ⟨sp,lo,act,dispatch⟩
    have path := sp.map (Q := RxDispatchTick w e sig b) fun _ _ _ _ _ s => s.1
    obtain ⟨k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩ := dispatch.entry
    have off := GuardedCpu.offlineSpan (rxPrefixGuarded b hb.1 dispatch.prefixPath)
      dev.scheduled.dma down
    have flag : StackOnly.HighCert.offline x :=
      Classical.byContradiction (fun up => rxOnline mt up off)
    have plan := rxDownCovered hb (kernelHandler call.env) dispatch act atD fresh hd perm mt dk flag
    refine (plan.history.map (Q := T) ?_).weaken ?_
    · rintro _ _ _ _ _ ⟨step,ok⟩
      exact ⟨⟨⟨⟨.inr (.inl step),step.2⟩,fun ev =>
        (ev (rxLeafProgress hb.1 step.1).guarded.empty).elim⟩,
        .inl (Leaf.checked hb.1 step.1).1.2⟩,ok⟩
    rintro s f ⟨run,bound,out⟩
    have tail := run.map (Q := RxDownTick w e sig b) fun _ _ _ _ _ s => s.1
    exact ⟨out.actual,out.covered,out.frame,⟨eio,out.answer⟩,i,a,path,by omega,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,.inl ⟨flag,tail,bound,out⟩⟩
  · obtain ⟨h,res⟩ := cut.1 down
    have active := (res.online down).2
    have idle : RxIdle (traceWith e sig b (j+1)).nic.dev := by
      cases dev with
      | offline unused =>
        obtain ⟨_,run⟩ := active
        have absent : (traceWith e sig b (j+1)).nic.dev.rx = none := by
          rcases unused.cold with cold | cold <;> rw [cold] <;> rfl
        cases absent.symm.trans run.ring.queue
      | online live => exact RxIdle.online (w := w) down live.idle.history live.toBetween.debt
      | teardown live debt => exact RxIdle.online down live.history debt
    obtain ⟨cost,pos,path⟩ := rxCallPlanCopy ent call svc nr entry cut
    have sent := rxIdlePlanCopy hb path call.covered idle ⟨h,active⟩
    refine ⟨cost,pos,(sent.onTrace (Q := T)
      (H := fun _ u => ¬ Tx.nicOffline KernelLinkMap.pinned u) rfl call.covered down ?_).weaken
        fun result => result.1⟩
    rintro k u v obs edge ⟨tick,ok⟩ atK cv up
    obtain ⟨_,next,out⟩ := edge.actual atK cv
    subst u v obs
    exact ⟨⟨⟨⟨tick,fun _ => up⟩,.inr up⟩,ok⟩,fun off => up ((RxCallTick.flag hb edge tick.1).symm.trans off)⟩

theorem rxGuardEventPlanMatchedCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (entry : RxDispatchCopy w e sig b j ip)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (CopyGuard.WithBoundary e sig b (RxOnlineEvent w e sig b (RxGuardTick w e sig b j))) cost (j+1)
      (traceWith e sig b (j+1)) (fun l y => RxCallExit w e sig b j ip l y ∧
        Transfer (traceWith e sig b) j l ∧ RxCallState w e sig b j l y ∧ Ledger w e sig b l ∧
        Retained w (traceWith e sig b) (obsWith e sig b) l) := by
  obtain ⟨cost,pos,path⟩ := rxEventPlanGuardCopy ent call svc nr entry cut
  let H : Resume.Post := fun t u => RxCallState w e sig b j t u ∧ Ledger w e sig b t ∧
    Retained w (traceWith e sig b) (obsWith e sig b) t
  have init : H (j+1) (traceWith e sig b (j+1)) :=
    ⟨RxCallState.start ent call svc nr,ent.balance,ent.current.1⟩
  refine ⟨cost,pos,(path.onTrace (Q := CopyGuard.WithBoundary e sig b (RxOnlineEvent w e sig b (RxGuardTick w e sig b j)))
    rfl call.covered init ?_).weaken ?_⟩
  · rintro t u v obs edge ⟨⟨⟨s,permit⟩,status⟩,ok⟩ atT cv ⟨state,balance,held⟩
    obtain ⟨guard,post⟩ := RxSentTick.advance ent.here.boot edge s atT cv state balance held
    exact ⟨⟨⟨⟨guard,permit⟩,status⟩,ok⟩,post⟩
  · rintro l y ⟨exit,_,_,post⟩
    exact ⟨exit,exit.transfer ent svc,post⟩

theorem rxRestPlanGuardCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (entry : RxDispatchCopy w e sig b j ip)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxMatchedTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (RxRestExit w e sig b j ip) := by
  obtain ⟨cost,pos,path⟩ := rxGuardEventPlanMatchedCopy ent call svc nr entry cut
  refine ⟨cost,pos,(path.mapState (Q := CopyGuard.WithBoundary e sig b (RxMatchedTick w e sig b j))
    (H := fun _ y => restricted w y.cpu.external) ent.here.restricted ?_).weaken ?_⟩
  · rintro k a c o _ ⟨⟨⟨s,permit⟩,status⟩,ok⟩ hm
    obtain ⟨checked,post⟩ := s.rest ent.here.boot.1 hm permit
    refine ⟨⟨⟨⟨s,checked⟩,?_⟩,ok⟩,post⟩
    rcases status with paired | up
    · exact .inl paired
    exact s.paired.imp_right fun filter => ⟨up,filter⟩
  · rintro l y ⟨⟨out,tr,state,balance,held⟩,_⟩
    obtain ⟨dev,reg⟩ := out.device ent.here.boot
    exact ⟨out,tr,state,balance,held,dev,reg⟩

theorem rxAnswerPlanGuardCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (entry : RxDispatchCopy w e sig b j ip)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxMatchedTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (fun l y =>
        RxRestExit w e sig b j ip l y ∧ AnswerStop w e sig b j 0 l y) := by
  obtain ⟨cost,pos,path⟩ := rxRestPlanGuardCopy ent call svc nr entry cut
  refine ⟨cost,pos,path.history.weaken ?_⟩
  rintro l y ⟨span,bound,out⟩
  have rest := span.map (Q := RxRestTick w e sig b j) fun _ _ _ _ _ s => RxMatchedTick.rest s.1
  exact ⟨out,out.ready ent call rest (rest.map fun _ _ _ _ _ s =>
    RxRestTick.answer ent.here.boot.1 s) (by omega)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
