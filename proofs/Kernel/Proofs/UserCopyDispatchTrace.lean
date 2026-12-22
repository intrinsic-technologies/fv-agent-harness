import Kernel.Proofs.UserCopyDispatchStart
import Kernel.Proofs.UserCopySites
import Kernel.Proofs.NetRunPidRule

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {i : Fin 16} {x : View} {ret pc : Addr} {op : Form} {n : Nat}
  {Q : View → Prop} {P : Addr → Prop} {a b : PlatformState}

structure Marked (i : Fin 16) (x : View) (pc : Addr) (op : Form) : Prop where
  checked : NetRun.Pid.Checked pc op
  noEntry : NoEntry pc
  arg : pc = lm.blockedRetryPc → x.regs[7] = Transport.proc lm i

inductive Tracked (i : Fin 16) (P : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Tracked i P 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Marked i x pc op → x.pc = pc → op.guard x →
      (∀ q, Avoids P (op.eval x q).write.journal) →
      (∀ q, Tracked i P n ((op.eval x q).apply x) Q) → Tracked i P (n+1) x Q

theorem BodySite.marked (site : BodySite pc op) : Marked i x pc op := by
  have test := site.skip
  refine ⟨NetRun.Pid.stamp pc op site.site ?_ site.mx ?_,⟨?_,?_,?_⟩,?_⟩
  · by_cases eq : pc = 0x202310
    · subst pc; revert test; decide
    simpa using eq
  · by_cases eq : pc = 0x205b90
    · subst pc; revert test; decide
    simpa using eq
  all_goals intro hit; subst pc; contradiction

theorem Tracked.body (proof : AvoidCert P BodySite n x Q) : Tracked i P n x Q := by
  induction proof with
  | done h => exact .done h
  | issue site pc guard avoid _ ih => exact .issue site.marked pc guard avoid ih

theorem Begins.tracked (path : Begins n x Q) (call : Caller i ret x)
    (sub : ∀ p, P p → Protected p) : Tracked i P n x Q := by
  obtain ⟨m,rfl,F,one,tail⟩ := path
  rw [Nat.add_comm]
  cases one with
  | issue site ip guard avoid cont =>
    obtain ⟨rfl,rfl⟩ := site
    refine .issue ⟨NetRun.Pid.stamp _ _ ip208280 rfl sameMx rfl,
      by unfold NoEntry; decide,fun _ => call.proc⟩ ip guard (fun q => (avoid q).mono sub) ?_
    intro q
    cases cont q with
    | done h => exact Tracked.body ((tail _ h).mono sub)

def Watch (i : Fin 16) (T : Check) : Check := fun k a c o =>
  T k a c o ∧ NoEntry a.cpu.RIP ∧
    (a.cpu.RIP = lm.blockedRetryPc → regRdi a.cpu = Transport.proc lm i)

theorem Marked.rdi (site : Marked i x pc op) (ip : x.pc = pc) (mt : Matches x (view a))
    (hit : a.cpu.RIP = lm.blockedRetryPc) : regRdi a.cpu = Transport.proc lm i := by
  change (view a).regs[7] = _
  rw [mt.regs]
  exact site.arg ((mt.pc.trans ip).symm.trans hit)

theorem activate {e : PlatformEnv} {sig : SignalSchedule} {T : Check} {k : Nat} {R : Resume.Post}
    (path : Resume.PlanCost e sig (Watch i T) n k a R) (pos : 0 < n)
    (actual : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (start : a.cpu.RIP = lm.blockedRetryPc)
    (priv : ∀ {t u v o}, T t u v o → u.cpu.CPL = 0) :
    Resume.PlanCost e sig (WithBoundary e sig b T) n k a (fun l c =>
      Active (traceWith e sig b) i l ∧ R l c) := by
  refine (path.history.onTrace (H := fun t _ => t = k ∨ Active (traceWith e sig b) i t)
    actual cov (.inl rfl) (Q := WithBoundary e sig b T) ?_).weaken ?_
  · rintro t u v o _ ⟨step,other,arg⟩ eq _ prev
    subst u
    refine ⟨⟨step,Boundary.other rfl other⟩,.inr ?_⟩
    by_cases hit : (traceWith e sig b t).cpu.RIP = lm.blockedRetryPc
    · exact Active.start (priv step) hit (arg hit)
    rcases prev with rfl | live
    · exact (hit (actual.symm ▸ start)).elim
    exact live.next (priv step) hit
  rintro l c ⟨⟨_,lo,out⟩,_,_,same|live⟩
  · omega
  exact ⟨live,out⟩

end Kernel.Proofs.Direct.CopyGuard.Dispatch
