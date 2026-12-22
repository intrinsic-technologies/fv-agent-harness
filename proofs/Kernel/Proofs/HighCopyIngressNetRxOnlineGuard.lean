import Kernel.Proofs.HighCopyIngressNetRxEndpoint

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

def RxMatchedTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Check :=
  fun k a c o => RxRestTick w e sig b j k a c o ∧
    (PairedAll w e sig b k a c o ∨ (¬ Tx.nicOffline KernelLinkMap.pinned a ∧
      ∃ i start h pkt live f, RxFilterTick w e sig b i start h pkt live f k a c o))

theorem RxMatchedTick.rest (s : RxMatchedTick w e sig b j k a c o) :
    RxRestTick w e sig b j k a c o := s.1

def RxOnlineEvent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (P : Check) : Check :=
  fun k a c o => RxEventTick P k a c o ∧
    (PairedAll w e sig b k a c o ∨ ¬ Tx.nicOffline KernelLinkMap.pinned a)

theorem rxEventPlanGuard (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (RxOnlineEvent w e sig b (RxSentTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (RxCallExit w e sig b j ip) := by
  have hb := ent.here.boot
  let T := RxOnlineEvent w e sig b (RxSentTick w e sig b j)
  by_cases down : Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b (j+1))
  · obtain ⟨dev,_⟩ := ent.src.user.system.device.transition hb ent.tr ent.src.registered
    obtain ⟨cost,len,first⟩ := rxDispatchPlan ent call svc nr
    refine ⟨cost+22,by omega,(first.history.map (Q := T) ?_).bind ?_⟩
    · intro _ _ _ _ _ tick
      have passive := Prefix.passive (b := b) hb.1 tick.1
      exact ⟨⟨⟨.inl tick,tick.2⟩,fun ev => (ev passive.1.empty).elim⟩,.inl passive.2.1.2⟩
    rintro i a ⟨path,lo,dispatch⟩
    obtain ⟨k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩ := dispatch.entry
    have off := GuardedCpu.offlineSpan (rxPrefixGuarded b hb.1 dispatch.prefixPath)
      dev.scheduled.dma down
    have flag : StackOnly.HighCert.offline x :=
      Classical.byContradiction (fun up => rxOnline mt up off)
    have plan := rxDownPlan hb (kernelHandler call.env) dispatch atD fresh hd perm mt dk flag
    refine (plan.history.map (Q := T) ?_).weaken ?_
    · intro _ _ _ _ _ step
      exact ⟨⟨⟨.inr (.inl step),step.2⟩,fun ev =>
        (ev (rxLeafProgress hb.1 step.1).guarded.empty).elim⟩,
        .inl (Leaf.checked hb.1 step.1).1.2⟩
    rintro s f ⟨tail,bound,out⟩
    exact ⟨out.actual,out.covered,out.frame,⟨eio,out.answer⟩,i,a,path,by omega,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,.inl ⟨flag,tail,bound,out⟩⟩
  · obtain ⟨cost,pos,path⟩ := rxEventPlan ent call svc nr cut
    refine ⟨cost,pos,(path.onTrace (Q := T)
      (H := fun _ u => ¬ Tx.nicOffline KernelLinkMap.pinned u) rfl call.covered down ?_).weaken
        fun result => result.1⟩
    rintro k u v obs edge tick atK cv up
    obtain ⟨_,next,out⟩ := edge.actual atK cv
    subst u v obs
    exact ⟨⟨tick,.inr up⟩,fun off => up ((RxCallTick.flag hb edge tick.1.1).symm.trans off)⟩

theorem rxGuardEventPlanMatched (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (RxOnlineEvent w e sig b (RxGuardTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (fun l y => RxCallExit w e sig b j ip l y ∧
        Transfer (traceWith e sig b) j l ∧ RxCallState w e sig b j l y ∧ Ledger w e sig b l ∧
        Retained w (traceWith e sig b) (obsWith e sig b) l) := by
  obtain ⟨cost,pos,path⟩ := rxEventPlanGuard ent call svc nr cut
  let H : Resume.Post := fun t u => RxCallState w e sig b j t u ∧ Ledger w e sig b t ∧
    Retained w (traceWith e sig b) (obsWith e sig b) t
  have init : H (j+1) (traceWith e sig b (j+1)) :=
    ⟨RxCallState.start ent call svc nr,ent.balance,ent.current.1⟩
  refine ⟨cost,pos,(path.onTrace (Q := RxOnlineEvent w e sig b (RxGuardTick w e sig b j))
    rfl call.covered init ?_).weaken ?_⟩
  · rintro t u v obs edge ⟨⟨s,permit⟩,status⟩ atT cv ⟨state,balance,held⟩
    obtain ⟨guard,post⟩ := RxSentTick.advance ent.here.boot edge s atT cv state balance held
    exact ⟨⟨⟨guard,permit⟩,status⟩,post⟩
  · rintro l y ⟨exit,_,_,post⟩
    exact ⟨exit,exit.transfer ent svc,post⟩

theorem rxRestPlanGuard (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RxMatchedTick w e sig b j) cost (j+1)
      (traceWith e sig b (j+1)) (RxRestExit w e sig b j ip) := by
  obtain ⟨cost,pos,path⟩ := rxGuardEventPlanMatched ent call svc nr cut
  refine ⟨cost,pos,(path.mapState (Q := RxMatchedTick w e sig b j)
    (H := fun _ y => restricted w y.cpu.external) ent.here.restricted ?_).weaken ?_⟩
  · rintro k a c o _ ⟨⟨s,permit⟩,status⟩ hm
    obtain ⟨checked,post⟩ := s.rest ent.here.boot.1 hm permit
    refine ⟨⟨⟨s,checked⟩,?_⟩,post⟩
    rcases status with paired | up
    · exact .inl paired
    exact s.paired.imp_right fun filter => ⟨up,filter⟩
  · rintro l y ⟨⟨out,tr,state,balance,held⟩,_⟩
    obtain ⟨dev,reg⟩ := out.device ent.here.boot
    exact ⟨out,tr,state,balance,held,dev,reg⟩

theorem rxAnswerPlanGuard (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RxMatchedTick w e sig b j) cost (j+1)
      (traceWith e sig b (j+1)) (fun l y =>
        RxRestExit w e sig b j ip l y ∧ AnswerStop w e sig b j 0 l y) := by
  obtain ⟨cost,pos,path⟩ := rxRestPlanGuard ent call svc nr cut
  refine ⟨cost,pos,path.history.weaken ?_⟩
  rintro l y ⟨span,bound,out⟩
  have rest := span.map (Q := RxRestTick w e sig b j) fun _ _ _ _ _ s => RxMatchedTick.rest s
  exact ⟨out,out.ready ent call rest (rest.map fun _ _ _ _ _ s =>
    RxRestTick.answer ent.here.boot.1 s) (by omega)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
