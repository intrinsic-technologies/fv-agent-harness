import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.UserCopyNoEntryRule
import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.VisitRandomCallAnswer

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (Fresh PidStep AtDispatchEntry IssuedCall)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

abbrev TraceCost (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  Caller.PlanCost (fun env schedule t _ => Boundary env schedule b t) e sig

theorem TraceCost.checked {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
    {i : Fin 16} {P : Check} {k n : Nat} {R : Resume.Post}
    (plan : Caller.PlanCost (Caller.handler i) e sig P n k x R)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (active : Active (traceWith e sig b) i k)
    (priv : ∀ {t a c o}, P t a c o → a.cpu.CPL = 0) :
    TraceCost e sig b P n k x R :=
  onTrace (P := P) plan actual cov active priv

theorem TraceCost.away {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
    {P : Check} {k n : Nat} {R : Resume.Post} (plan : NoPlan e sig P n k x R)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k) :
    TraceCost e sig b P n k x R :=
  (offTrace plan actual cov (fun s => s.2)).map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩

theorem framedEntry [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}
    (call : IssuedCall w e sig b j i n ip) (cost : Nat)
    (nr : (regRax (traceWith e sig b j).cpu).toNat < 34 ∧
      cost = Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat) :
    ∃ c0, TraceCost e sig b (Prefix w e sig) (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c => Active (traceWith e sig b) i l ∧ ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (SlotModel.SysTransition.History.Step w e sig) k a l c ∧ k+cost ≤ l ∧
        SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ x, (∃ y, Fresh i (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x) ∧
          Matches x (view c)) := by
  obtain ⟨small,rfl⟩ := nr
  obtain ⟨c0,_,first⟩ := entryDriverChecked call
  refine ⟨c0,(first.history.map (Q := WithBoundary e sig b (Prefix w e sig))
    fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩).bind ?_⟩
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1.1
  have plan := Dispatch.dispatch
    (n := Dispatch.cost (regRax (traceWith e sig b j).cpu).toNat)
    (R := fun y => SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae)
    ent call.env (by
      intro y fresh
      have saved := (fresh.user _ ent.origin.regs).1
      rw [← saved]
      exact Dispatch.ordinary fresh.toCaller (by rw [saved]; exact small))
  apply (plan.history.map (Q := WithBoundary e sig b (Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inr s.1.1,s.2⟩)).weaken
  rintro l c ⟨hist,lo,live,sel,kp,dk,x,run,mt⟩
  exact ⟨live,k,a,pre,lo0,ent,
    SlotModel.SysTransition.Driver.Framed.Step.path (hist.map fun _ _ _ _ _ h => h.1.1),
    lo,sel,kp,dk,x,run,mt⟩

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Lean Elab Command in
run_cmd liftCoreM do
  Kernel.Proofs.CopyReplay.run ⟨`Kernel.Proofs.CopyTimedReply,Kernel.Proofs.CopyReplay.rowRules⟩
    #[``Kernel.Proofs.Direct.SlotModel.RandomRow.Replied.answerFramed]
