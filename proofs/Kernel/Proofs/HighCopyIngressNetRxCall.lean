import Kernel.Proofs.HighCopyIngressNetRxCounts
import Kernel.Proofs.HighCopyIngressNetRxDown

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.DwordCompare (eio)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.NetRun.DeferredTx (Retained)
open Direct.RunGuardCold.Cost (bindVariable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a f : PlatformState} {i j n s : Nat} {ip : Addr} {x : View}

def RxCallTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Check :=
  fun k u v o => RxDispatchTick w e sig b k u v o ∨ RxDownTick w e sig b k u v o ∨
    ∃ x, RxOnlineTick w e sig b j x k u v o

def RxReturned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (x : View) (i : Nat) (a : PlatformState) : Resume.Post :=
  fun s f =>
    (StackOnly.HighCert.offline x ∧ Span e sig (RxDownTick w e sig b) i a s f ∧
      i+22 ≤ s ∧ RxDownExit w e sig b j i a s f) ∨
    (¬ StackOnly.HighCert.offline x ∧ Span e sig (RxOnlineTick w e sig b j x) i a s f ∧
      ∃ h l d, Span e sig (RxProbeTick w e sig b) i a l d ∧ i+19 ≤ l ∧
        RunService.Counters x.ram h ∧ RxProbe w e sig b h x i a l d ∧
        RxRouteState e sig b j l d ∧ Retained w (traceWith e sig b) (obsWith e sig b) l ∧
        RxAfter w e sig b j h x l d s f ∧ RxCounts e sig b j h d s f)

structure RxCallExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) (s : Nat) (f : PlatformState) : Prop where
  actual : traceWith e sig b s = f
  covered : CoveredPrefix e sig b s
  frame : Frame RxKeep (traceWith e sig b j).cpu.external f.cpu.external
  answer : ∃ r, ScheduledAnswer w e (traceWith e sig b) j 0 r f
  route : ∃ i a, Span e sig (RxDispatchTick w e sig b) (j+1) (traceWith e sig b (j+1)) i a ∧
    j+1+195 ≤ i ∧ RxDispatch w e sig b j ip i a ∧
    ∃ k c y x, AtDispatchEntry w e sig b j 0 ip k c ∧ k+195 ≤ i ∧
      Kept c a ∧ DataKept c a ∧ Fresh 0 (view c) y ∧ SysTransition.Handler y 35 0x200cae x ∧
      Permitted 0 y ∧ Matches x (view a) ∧ x.regs[7] = 0x20d210 ∧
      x.regs[6] = regRdi (traceWith e sig b j).cpu ∧ x.regs[2] = regRsi (traceWith e sig b j).cpu ∧
      RxReturned w e sig b j x i a s f

theorem rxCallPlan (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1))) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RxCallTick w e sig b j) cost (j+1)
      (traceWith e sig b (j+1)) (RxCallExit w e sig b j ip) := by
  obtain ⟨cost,len,first⟩ := rxDispatchPlan ent call svc nr
  let T := RxCallTick w e sig b j
  let R := RxCallExit w e sig b j ip
  suffices ∃ m, Resume.PlanCost e sig T (cost+m) (j+1) (traceWith e sig b (j+1)) R by
    obtain ⟨m,plan⟩ := this
    exact ⟨cost+m,by omega,plan⟩
  refine bindVariable (first.history.map (Q := T) fun _ _ _ _ _ tick => .inl tick) ?_
  rintro i a ⟨path,lo,dispatch⟩
  obtain ⟨k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩ := dispatch.entry
  have low : j+1+195 ≤ i := by omega
  by_cases down : StackOnly.HighCert.offline x
  · have plan := rxDownPlan ent.here.boot (kernelHandler call.env) dispatch atD fresh hd perm mt dk down
    refine ⟨22,(plan.history.map (Q := T) fun _ _ _ _ _ step => .inr (.inl step)).weaken ?_⟩
    rintro s f ⟨tail,bound,out⟩
    exact ⟨out.actual,out.covered,out.frame,⟨eio,out.answer⟩,i,a,path,low,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,.inl ⟨down,tail,bound,out⟩⟩
  · obtain ⟨m,plan⟩ := rxOnlinePlan ent call svc nr cut dispatch atD fresh hd perm mt dk dest size down
    refine ⟨19+m,(plan.history.map (Q := T) fun _ _ _ _ _ step => .inr (.inr ⟨x,step⟩)).weaken ?_⟩
    rintro s f ⟨tail,_,h,l,d,steps,bound,counts,probe,route,held,post⟩
    obtain ⟨cov,actual,_⟩ := tail.traced dispatch.actual dispatch.covered
    obtain ⟨r,reply,_⟩ := post.2
    exact ⟨actual,cov,post.1,⟨r,reply⟩,i,a,path,low,dispatch,
      k,c,y,x,atD,time,kp,dk,fresh,hd,perm,mt,proc,dest,size,
      .inr ⟨down,tail,h,l,d,steps,bound,counts,probe,route,held,post,
        post.counters dispatch mt down counts probe⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
