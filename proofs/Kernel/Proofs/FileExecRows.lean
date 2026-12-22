import Kernel.Proofs.FileExecStages
import Kernel.Proofs.ProcessFileRegularResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessRun.ExecPre (InodeSource)
open SlotModel.ProcessRun.Family (CommitInput ExecProgress ExecReplyWords)
open Assembly.Slice (ExecFreshReady ExitedStop)
open Regular (NextUser)
set_option autoImplicit false

def Unmodified : Regular.Result := fun _ e sig b j _ _ _ d =>
  Frame SlotModel.SysSeek.ReadByte (traceWith e sig b j).cpu.external d.cpu.external ∧
  Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external d.cpu.external

def CommitStop : Regular.Result := fun w e sig b j i ip l d =>
  CommitInput w e sig b j i ip l d ∧ ExecProgress w e sig b j i l d ∧ i ≠ 0 ∧
  (∃ num, InodeSource d.cpu.external num ∧ num ≠ 2) ∧ ExecReplyWords i d.cpu.external ∧
  Unmodified w e sig b j i ip l d

def ToSchedule (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i n ip l m a}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 23 →
    j < m → CommitStop w e sig b j i ip m a → CoveredPrefix e sig b l →
    NextUser (traceWith e sig b) j l → m ≤ l → P a.cpu.external →
    ∃ r x, j < r ∧ r ≤ l ∧ traceWith e sig b r = x ∧ P x.cpu.external ∧
      (ExecFreshReady w e sig b i r x ∨ ExitedStop w e sig b j i r x)

def AfterImage (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i r x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    ExecFreshReady w e sig b i r x →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < r → r ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

def AfterExit (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i r x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    ExitedStop w e sig b j i r x →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < r → r ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

def AfterCommit (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i n ip l m a}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 23 →
    j < m → CommitStop w e sig b j i ip m a → CoveredPrefix e sig b l →
    NextUser (traceWith e sig b) j l → m ≤ l → P a.cpu.external →
    P (traceWith e sig b l).cpu.external

theorem afterCommit {P : Ram → Prop} (steps : ToSchedule P)
    (fresh : AfterImage P) (exit : AfterExit P) : AfterCommit P := by
  intro w e sig b j i n ip l m a entry issued nr lo stop cov next hi old
  obtain ⟨r,x,jr,rl,_,kept,ready|dead⟩ := steps entry issued nr lo stop cov next hi old
  · exact fresh entry ready cov next jr rl kept
  exact exit entry dead cov next jr rl kept

end Kernel.Proofs.Direct.ProcessFiles.Exec
