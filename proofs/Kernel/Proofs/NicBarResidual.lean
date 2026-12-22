import Kernel.Proofs.NicBarPending

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 500000

def Residual (s : TraceStates) (obs : TraceEvents) (d sample k : Nat) : Prop :=
  Console.LinkResult s obs d sample k

def SampleStep (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => o.mmioWrites = [] ∧ EgressRun.RegisterStep e sig k x y o

variable {s : TraceStates} {obs : TraceEvents} {d sample j k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}

theorem Residual.next (h : Residual s obs d sample k) (pre : DisabledAt s obs d k)
    (ds : d < sample) (sk : sample ≤ k) (step : Console.LinkStep (s k) (s (k+1)) (obs k))
    (paid : (s sample).nic.dev.ctrl.credits = (s sample).nic.dev.ctrl.produced+16) :
    Residual s obs d sample (k+1) :=
  Console.LinkResult.next h pre.pending ds sk pre.was
    (fun t lo hi => (pre.since t lo hi).1) paid step

theorem DisabledAt.residual (h : DisabledAt (traceWith e sig b) (obsWith e sig b) d sample)
    (path : Span e sig (SampleStep e sig) sample x j y)
    (actual : traceWith e sig b sample = x) (cov : CoveredPrefix e sig b sample)
    (credit : x.nic.dev.ctrl.credits = x.nic.dev.ctrl.produced+16)
    (link : x.nic.dev.ctrl.link = true) :
    DisabledAt (traceWith e sig b) (obsWith e sig b) d j ∧
      Residual (traceWith e sig b) (obsWith e sig b) d sample j := by
  subst x
  have initial : Residual (traceWith e sig b) (obsWith e sig b) d sample sample :=
    .inl ⟨rfl,credit,link⟩
  have run := path.fold (fun k z => CoveredPrefix e sig b k ∧ traceWith e sig b k = z ∧
    sample ≤ k ∧ DisabledAt (traceWith e sig b) (obsWith e sig b) d k ∧
    Residual (traceWith e sig b) (obsWith e sig b) d sample k)
    ⟨cov,rfl,Nat.le_refl _,h,initial⟩ (by
      rintro k a c r ⟨covered,atK,le,pre,tail⟩ edge ⟨quiet,checked⟩
      obtain ⟨done,after,log⟩ := edge.actual atK covered
      subst a
      obtain ⟨post,step⟩ := pre.now.next edge quiet checked
      have next : Console.LinkStep (traceWith e sig b k) (traceWith e sig b (k+1))
          (obsWith e sig b k) := by rw [after,log]; exact step
      exact ⟨done,after,Nat.le_succ_of_le le,pre.next ⟨by rw [after]; exact post,next.toQueueEdge⟩,
        tail.next pre h.lt le next credit⟩)
  exact run.2.2.2

end Kernel.Proofs.Direct.NicBar
