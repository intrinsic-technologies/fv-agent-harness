import Kernel.Proofs.ProcessFilePoolPlan
import Kernel.Proofs.ProcessOutsideFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessOutside (DenyPlan RefusedPlan PidPlan SeekFilePlan)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false

def AllowedRow (number : Nat → Prop) : Prop :=
  ∀ {w e sig b i v n ip j}, PhysicalEntry LiveQueueVisits w e sig b i v →
    IssuedCall w e sig b i v n ip →
    let s := traceWith e sig b
    number (ProcessView.nr s i) → CoveredPrefix e sig b j → Interval s i j →
    (v = 1 → ProcessView.nr s i ∉ [5,23,25,28,29]) →
    ProcessRun.field (s i) v ProcessRun.lm.procFsCapOff ≠ 0 → Keeps s (i+1) j

theorem checkedRow {number : Nat → Prop} (schedule : AnswerSchedule) (deny : DenyPlan)
    (checked : ∀ n, number n → ProcessFiles.CheckedNumber n)
    (allow : AllowedRow number) : Row number := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part keep fd o u held
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact fromPlan schedule ent cov part (deny ent call (checked _ nr) cap) held
  exact allow ent call nr cov part keep cap held

theorem refusedRow (schedule : AnswerSchedule) (plan : RefusedPlan) : Row (fun n => 37 ≤ n) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o u held
  exact fromPlan schedule ent cov part (plan ent call (.inl nr)) held

theorem pidRow (schedule : AnswerSchedule) (plan : PidPlan) : Row (fun n => n = 31) :=
  numberRow schedule plan

theorem seekRow (schedule : AnswerSchedule) (plan : SeekFilePlan) : Row (fun n => n = 6) :=
  numberRow schedule plan

end Kernel.Proofs.Direct.ProcessFilePool
