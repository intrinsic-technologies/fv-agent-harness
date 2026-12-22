import Kernel.Proofs.HighCopyIngressNetRxServiceStep
import Kernel.Proofs.HighCopyIngressNetRxAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.DwordCompare (eio)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i j n : Nat} {ip : Addr} {R : Resume.Post}

def RxSentTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Check :=
  fun k u v obs => RxCallTick w e sig b j k u v obs ∧ SentAt w e sig b k ∧
    RunIngress.ServiceAt e (steppedWith e sig b k)

theorem rxServiceSpan {l : Nat} {c : PlatformState} (hw : valid w)
    (path : Span e sig (RxCallTick w e sig b j) i a l c)
    (idle : RxIdle a.nic.dev) (receiver : ∃ h, RunService.Active e sig b h [] i a) :
    Span e sig (fun k u v obs => RxCallTick w e sig b j k u v obs ∧
      RunIngress.ServiceAt e (raiseSignal (sig k) u)) i a l c := by
  let K : Check := fun k u v obs => RxCallTick w e sig b j k u v obs ∧
    RunIngress.ServiceAt e (raiseSignal (sig k) u)
  have full := path.fold (fun k u => Span e sig K i a k u ∧ RxIdle u.nic.dev ∧
      ∃ h, RunService.Active e sig b h [] k u)
    ⟨.zero _ _,idle,receiver⟩ (by
      rintro k u v obs ⟨prior,old,h,active⟩ edge tick
      have events := (RxSite.events hw (RxCallTick.site tick)).passive
      obtain ⟨service,post⟩ :=
        rxServiceStep (RxCallTick.device hw edge tick).1 events old ⟨h,active⟩
      exact ⟨prior.snoc edge ⟨tick,service⟩,(old.edge active.scheduled.dma edge events).1,post⟩)
  exact full.1

theorem rxIdlePlan (hb : Booted pin w e b)
    (path : Resume.PlanCost e sig (RxCallTick w e sig b j) n i (traceWith e sig b i) R)
    (cov : CoveredPrefix e sig b i) (idle : RxIdle (traceWith e sig b i).nic.dev)
    (receiver : ∃ h, RunService.Active e sig b h [] i (traceWith e sig b i)) :
    Resume.PlanCost e sig (RxSentTick w e sig b j) n i (traceWith e sig b i) R := by
  let H : Resume.Post := fun k u =>
    RxIdle u.nic.dev ∧ ∃ h, RunService.Active e sig b h [] k u
  refine (path.onTrace (Q := RxSentTick w e sig b j) (H := H)
    rfl cov ⟨idle,receiver⟩ ?_).weaken (fun result => result.1)
  rintro k u v obs edge tick atK cv ⟨old,active⟩
  obtain ⟨_,next,out⟩ := edge.actual atK cv
  subst u v obs
  have events := (RxSite.events hb.1 (RxCallTick.site tick)).passive
  obtain ⟨service,receiver'⟩ :=
    rxServiceStep (RxCallTick.device hb.1 edge tick).1 events old active
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  obtain ⟨after,no⟩ := old.edge dma edge events
  exact ⟨⟨tick,(fun sent => (sent no).elim),service⟩,after,receiver'⟩

def RxEventTick (P : Check) : Check :=
  fun k a c o => P k a c o ∧ (o.mmioWrites ≠ [] → ¬ Tx.nicOffline KernelLinkMap.pinned a)

theorem rxEventPlan (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RxEventTick (RxSentTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (RxCallExit w e sig b j ip) := by
  have hb := ent.here.boot
  have dev := (ent.src.user.system.device.transition hb ent.tr ent.src.registered).1
  by_cases down : Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b (j+1))
  · obtain ⟨cost,len,first⟩ := rxDispatchPlan ent call svc nr
    let T := RxEventTick (RxSentTick w e sig b j)
    refine ⟨cost+22,by omega,(first.history.map (Q := T)
      fun _ _ _ _ _ tick => ⟨⟨.inl tick,tick.2⟩,fun ev =>
        (ev (SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 tick.1).1.empty).elim⟩).bind ?_⟩
    rintro i a ⟨path,lo,dispatch⟩
    obtain ⟨k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩ := dispatch.entry
    have off := GuardedCpu.offlineSpan (rxPrefixGuarded b hb.1 dispatch.prefixPath)
      dev.scheduled.dma down
    have flag : StackOnly.HighCert.offline x :=
      Classical.byContradiction (fun up => rxOnline mt up off)
    have plan := rxDownPlan hb (kernelHandler call.env) dispatch atD fresh hd perm mt dk flag
    refine (plan.history.map (Q := T) fun _ _ _ _ _ step =>
      ⟨⟨.inr (.inl step),step.2⟩,fun ev =>
        (ev (rxLeafProgress hb.1 step.1).guarded.empty).elim⟩).weaken ?_
    rintro s f ⟨tail,bound,out⟩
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
    obtain ⟨cost,pos,path⟩ := rxCallPlan ent call svc nr cut
    have sent := rxIdlePlan hb path call.covered idle ⟨h,active⟩
    let T := RxEventTick (RxSentTick w e sig b j)
    refine ⟨cost,pos,(sent.onTrace (Q := T)
      (H := fun _ u => ¬ Tx.nicOffline KernelLinkMap.pinned u) rfl call.covered down ?_).weaken
        fun result => result.1⟩
    rintro k u v obs edge tick atK cv up
    obtain ⟨_,next,out⟩ := edge.actual atK cv
    subst u v obs
    exact ⟨⟨tick,fun _ => up⟩,fun off => up ((RxCallTick.flag hb edge tick.1).symm.trans off)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
