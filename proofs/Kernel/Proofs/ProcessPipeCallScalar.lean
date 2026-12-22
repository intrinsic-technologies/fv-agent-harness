import Kernel.Proofs.ProcessPipeCallContracts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat}
local notation "run" => traceWith e sig b

theorem scalarAttempts (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (sim : Refinement.Match e sig b) (first : FirstUser run k)
    (cov : CoveredPrefix e sig b (k+n)) (obs : Observed run k n) :
    ScalarAttempts w e sig b k n := by
  dsimp only [ScalarAttempts]
  intro i j u p wr sp ret limit iss entry h
  have cu : CoveredPrefix e sig b u := cov.mono limit
  have ci : i ≠ 0 → i ≠ 0 := fun hi => hi
  cases wr with
  | false =>
    have source := h.source
    simp only [Bool.false_eq_true,ite_false] at source
    obtain ⟨caller,st,resident,arg,diff⟩ := source
    obtain ⟨fd,o,num,slot,tag,obj⟩ := h.choice
    have used : SysRead.Used i (view (run u)) o :=
      ⟨fd,num,(Write.slotValue (run u).cpu.external i fd).trans slot⟩
    rcases readReceiptPlan (p := row p) he h.ready h.seg ci sim cu rfl caller st resident
        arg diff h.code used tag obj with
      ⟨empty,m,pos,plan⟩ | ⟨data,m,pos,plan⟩
    · exact ⟨_,_,m,pos,plan,emptyContract hw sim cu iss entry st empty⟩
    exact ⟨_,_,m,pos,plan,dataContract hw sim cu obs first iss entry st data⟩
  | true =>
    have src : Write.Source w i sp ret (view (run u)) := h.source
    have path : Write.PipePath i (sp+80) ret (view (run u)) (row p) := by
      refine ⟨src.call,h.choice,?_⟩
      obtain ⟨fd,o,_,slot,kind,obj⟩ := h.choice
      obtain ⟨q,eq,bound⟩ := Write.activePipe src.tables.files src.tables.balanced
        src.tables.ends slot kind
      have same : q = row p := Fin.ext (eq.symm.trans obj)
      rw [← same]
      exact bound
    obtain ⟨m,pos,plan⟩ := writeReceiptPlan (j := u) (sig := sig) he hw ci src path
      h.ready h.seg h.code
    exact ⟨_,_,m,pos,plan,writeContract hw sim cu obs first iss entry src h.choice⟩

theorem attemptsOfRows {d : Definitions.Destination}
    (conf : Definitions.ConfinementGuarantee pin d) (boot : Booted pin w e b)
    (sim : Refinement.Match e sig b) (first : FirstUser run k)
    (cov : CoveredPrefix e sig b (k+n)) (rows : ∀ m < n, RowsAt e sig b (k+m)) :
    Rings.Journal run k n ∧ ScalarAttempts w e sig b k n := by
  have obs := observedOfRows conf boot sim first cov rows
  exact ⟨obs.journal,scalarAttempts boot.1 boot.2.1 sim first cov obs⟩

end Kernel.Proofs.Direct.ProcessPipeCall
