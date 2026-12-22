import Kernel.Proofs.UserCopyNetRxBody
import Kernel.Proofs.HighCopyIngressNetRxWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.NetRun.DeferredTx (Retained)
open Direct.RunGuardCold.Cost (bindVariable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {x : View}

def RxDispatchCopy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) : Prop :=
  ∃ cost, (cost = 195 ∨ cost = 208) ∧
    Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxDispatchTick w e sig b))
      cost (j+1) (traceWith e sig b (j+1))
      (fun i a => CopyGuard.Active (traceWith e sig b) 0 i ∧ RxDispatch w e sig b j ip i a)

variable {u y : View}

theorem rxDownCovered (hb : Booted pin w e b)
    (handler : KernelHandler w e sig)
    (dispatch : RxDispatch w e sig b j ip i a)
    (active : CopyGuard.Active (traceWith e sig b) 0 i)
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (mt : Matches x (view a)) (data : DataKept c a)
    (down : StackOnly.HighCert.offline x) :
    Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxDownTick w e sig b)) 22 i a (RxDownExit w e sig b j i a) := by
  have plan := Kernel.Proofs.CopyNetRx.Kernel.Proofs.Direct.SlotModel.NetRow.rxDownPlan
    hb handler dispatch atD fresh hd perm mt data down
  exact CopyGuard.onTrace plan dispatch.actual dispatch.covered active
    (fun step => step.1.1.1.kernel.priv.1)

open Direct.SlotModel.DwordCompare (eio)

theorem rxCallPlanCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (entry : RxDispatchCopy w e sig b j ip)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (RxCallTick w e sig b j)) cost (j+1)
      (traceWith e sig b (j+1)) (RxCallExit w e sig b j ip) := by
  obtain ⟨cost,len,first⟩ := entry
  let T := CopyGuard.WithBoundary e sig b (RxCallTick w e sig b j)
  let R := RxCallExit w e sig b j ip
  suffices ∃ m, Resume.PlanCost e sig T (cost+m) (j+1) (traceWith e sig b (j+1)) R by
    obtain ⟨m,plan⟩ := this
    exact ⟨cost+m,by omega,plan⟩
  refine bindVariable (first.history.map (Q := T) fun _ _ _ _ _ tick => ⟨.inl tick.1,tick.2⟩) ?_
  rintro i a ⟨sp,lo,active,dispatch⟩
  have path := sp.map (Q := RxDispatchTick w e sig b) fun _ _ _ _ _ t => t.1
  obtain ⟨k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩ := dispatch.entry
  have low : j+1+195 ≤ i := by omega
  by_cases down : StackOnly.HighCert.offline x
  · have plan := rxDownCovered ent.here.boot (kernelHandler call.env) dispatch active atD fresh hd perm mt dk down
    refine ⟨22,(plan.history.map (Q := T) fun _ _ _ _ _ step => ⟨.inr (.inl step.1),step.2⟩).weaken ?_⟩
    rintro s f ⟨post,bound,out⟩
    have tail := post.map (Q := RxDownTick w e sig b) fun _ _ _ _ _ t => t.1
    exact ⟨out.actual,out.covered,out.frame,⟨eio,out.answer⟩,i,a,path,low,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,.inl ⟨down,tail,bound,out⟩⟩
  · obtain ⟨m,raw⟩ := Kernel.Proofs.CopyNetRx.Kernel.Proofs.Direct.SlotModel.NetRow.rxOnlinePlan
      ent call svc nr cut dispatch atD fresh hd perm mt dk dest size down
    have plan := CopyGuard.onTrace (P := RxOnlineTick w e sig b j x)
      raw dispatch.actual dispatch.covered active (fun step =>
        (RxCallTick.words (b := b) (j := j) ent.here.boot.1 (.inr (.inr ⟨x,step⟩))).priv.1)
    refine ⟨19+m,(plan.history.map (Q := T) fun _ _ _ _ _ step => ⟨.inr (.inr ⟨x,step.1⟩),step.2⟩).weaken ?_⟩
    rintro s f ⟨run,_,h,l,d,steps,bound,counts,probe,route,held,post⟩
    have tail := run.map (Q := RxOnlineTick w e sig b j x) fun _ _ _ _ _ t => t.1
    obtain ⟨cov,actual,_⟩ := tail.traced dispatch.actual dispatch.covered
    obtain ⟨r,reply,_⟩ := post.2
    exact ⟨actual,cov,post.1,⟨r,reply⟩,i,a,path,low,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,
      .inr ⟨down,tail,h,l,d,steps,bound,counts,probe,route,held,post,
        post.counters dispatch mt down counts probe⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
