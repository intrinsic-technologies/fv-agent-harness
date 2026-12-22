import Kernel.Proofs.NetRunPidPlan
import Kernel.Proofs.NetRunGetpid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l t n : Nat} {ip : Addr}

theorem Uncharged.pidSpan (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (path : Span e sig (Pid.Step w e sig) k a l c) :
    Uncharged e sig b l c ∧ ∀ u, k ≤ u → u < l → Obligation w e sig b u := by
  refine path.fold (fun t x => Uncharged e sig b t x ∧
    ∀ u, k ≤ u → u < t → Obligation w e sig b u) ⟨h,fun _ lo hi => by omega⟩ ?_
  rintro t x y o ⟨old,seen⟩ edge step
  obtain ⟨tick,post⟩ := old.kernel_tick hb edge step.history.request.kernel step.other step.bytes
  refine ⟨post,?_⟩
  intro u lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact seen u lo lt
  · exact tick

theorem Uncharged.pidUntil (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (src : AtDispatchEntry w e sig b j i ip k a) (nr : regRax (traceWith e sig b j).cpu = 31)
    (le : k ≤ t) :
    ∃ l, k ≤ l ∧ l ≤ t ∧ Uncharged e sig b l (traceWith e sig b l) ∧
      (∀ u, k ≤ u → u < l → Obligation w e sig b u) ∧
      ((k + 202 ≤ l ∧ History.Scheduled w e sig b j i ip k a 202
        (History.pid (traceWith e sig b) j i) l (traceWith e sig b l)) ∨
       (l = t ∧ History.Cut w e sig b j i ip k a l)) := by
  rcases (Pid.plan src hb.2.1 nr).until le with ⟨l,c,path,lo,hi,done⟩ | ⟨c,path⟩
  · have state := done.dispatch.state
    subst c
    obtain ⟨post,ticks⟩ := h.pidSpan hb path
    exact ⟨l,by omega,hi,post,ticks,.inl ⟨lo,done⟩⟩
  · have state := (path.traced src.state src.covered).2.1
    subst c
    obtain ⟨post,ticks⟩ := h.pidSpan hb path
    exact ⟨t,le,Nat.le_refl _,post,ticks,.inr ⟨rfl,History.cutOf src (Pid.Step.path path)⟩⟩

end Kernel.Proofs.Direct.NetRun
