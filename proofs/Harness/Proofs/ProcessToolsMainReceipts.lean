import Harness.Proofs.ProcessToolsMainTravel
import Harness.Proofs.ProcessToolsMainFileVisit
import Harness.Proofs.ProcessWorkPathsManifest

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Away Call Next)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open ToolsEffects (Entry manifest)
open Installer (accumulated)
open Harness.Proofs.ProcessWorkspace (Row Matches Receipt)
open ToolsShared (CPU)

variable {r : KernelRun} {k n j l i : Nat} {e : Entry} {v : BitVec 32}
    {op : FileOp} {code : BitVec 64} {who : Attribution} {s : CPU}

def Recorded (r : KernelRun) (k n j i : Nat) (v : BitVec 32) (op : FileOp) : Prop :=
  ∃ xs qs, SetupRows r k j xs ∧ Matches r k (k+n) True xs qs ∧ ManifestTrace qs i v op

theorem Recorded.mkdir (hit : FirstMkdir r j s) (lo : k ≤ j)
    (empty : Pipes.taken r k (j-k) .command = [])
    (row : Receipt r k (k+n) (j,1) (.setup 0 mkdirAttempt)) :
    Recorded r k n (j+1) 0 1 .opening := by
  have none : SetupRows r k j [] := .empty (fun h _ lt => hit.fresh h lt)
  have file : ToolIO.FileNumber (r.state j) 1 := by
    unfold ToolIO.FileNumber
    rw [hit.nr]
    exact .inl (by decide)
  exact ⟨[(j,1)],[.setup 0 mkdirAttempt],none.issue lo hit.issue.call file empty,
    .cons row (.nil fun _ => rfl),.mkdir⟩

def AfterOp (r : KernelRun) (k n j i : Nat) (v : BitVec 32) :
    Sum Bool FileOp → Prop
  | .inl ok => Recorded r k n j (i+1) (accumulated v ok) .opening
  | .inr next => Recorded r k n j i v next

theorem Recorded.issue (h : Recorded r k n j i v op) (lo : k ≤ j)
    (empty : Pipes.taken r k (j-k) .command = [])
    (call : Call large r.state 1 j) (file : ToolIO.FileNumber (r.state j) 1)
    (index : manifest[i]? = some e) (valid : op.valid e code) (range : op.inRange e)
    (row : Receipt r k (k+n) (j,1) (.setup i (op.attempt e code))) :
    AfterOp r k n (j+1) i v (op.after e code) := by
  obtain ⟨xs,qs,log,receipts,trace⟩ := h
  have appended := log.issue lo call file empty
  have matched := receipts.snoc row
  cases eq : op.after e code with
  | inl ok => exact ⟨_,_,appended,matched,trace.done index valid range eq⟩
  | inr next => exact ⟨_,_,appended,matched,trace.more index valid range eq⟩

theorem Recorded.away (h : Recorded r k n (j+1) i v op)
    (lt : j < l) (away : Away r.state 1 j l) : Recorded r k n l i v op := by
  obtain ⟨xs,qs,log,receipts,trace⟩ := h
  exact ⟨xs,qs,log.away lt away,receipts,trace⟩

theorem Recorded.skip (h : Recorded r k n j i v op) (le : j ≤ l)
    (miss : ∀ t, j ≤ t → t < l → ¬ Call large r.state 1 t) : Recorded r k n l i v op := by
  obtain ⟨xs,qs,log,receipts,trace⟩ := h
  exact ⟨xs,qs,log.extend le (fun t lo hi call => (miss t lo hi call).elim),receipts,trace⟩

theorem Recorded.none (h : Recorded r k n j i v op)
    (miss : ¬ Call large r.state 1 j) : Recorded r k n (j+1) i v op := by
  apply h.skip (Nat.le_succ _)
  intro t lo hi
  exact (show t = j by omega).symm ▸ miss

theorem Recorded.ready (h : Recorded r k n j 4 v .opening)
    (hi : j ≤ k+n) (yes : v ≠ 0) : SetupAt r k n j := by
  obtain ⟨xs,qs,log,receipts,trace⟩ := h
  intro later children
  have eq := (log.extend hi later).all children
  exact trace.startup (by rw [eq]; exact receipts) (fun _ => ⟨rfl,yes⟩)

theorem Recorded.closed (h : Recorded r k n (j+1) i v op)
    (owns : CommandIssues r k n who) (hi : j < k+n) (away : Away r.state 1 j (k+n))
    (start : ProcessView.User r.state j 1) (empty : Pipes.taken r k (j-k) .command = [])
    (other : Call large r.state 1 j → ProcessView.nr r.state j ≠ 0 ∧ ProcessView.nr r.state j ≠ 2) :
    FinalCut r k n := by
  have same := taken_same owns start away (Nat.le_of_lt hi) (Nat.le_refl _)
    (fun call _ bad => bad.elim (other call).1 (other call).2)
  rw [Nat.add_sub_cancel_left,empty] at same
  have zero : ToolIO.frames r k n = [] := by unfold ToolIO.frames; rw [same]; rfl
  refine ⟨?_,Earlier.empty same⟩
  intro children
  obtain ⟨xs,qs,log,receipts,trace⟩ := h.away hi away
  exact trace.startup (by rw [log.all children]; exact receipts) (fun nonempty => (nonempty zero).elim)

theorem AfterOp.closed {result : Sum Bool FileOp} (h : AfterOp r k n (j+1) i v result)
    (owns : CommandIssues r k n who) (hi : j < k+n) (away : Away r.state 1 j (k+n))
    (start : ProcessView.User r.state j 1) (empty : Pipes.taken r k (j-k) .command = [])
    (numbers : ProcessView.nr r.state j ∈ [1,4,5,10]) : FinalCut r k n := by
  have other : ∀ x ∈ ([1,4,5,10] : List Nat), x ≠ 0 ∧ x ≠ 2 := by decide
  cases result <;> unfold AfterOp at h <;>
    exact h.closed owns hi away start empty (fun _ => other _ numbers)

end JobChannel.HTTPS.Agent.ProcessTools.Main
