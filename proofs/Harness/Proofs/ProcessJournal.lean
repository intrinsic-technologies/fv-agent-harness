import Kernel.Spec.Guarantees.ProcessView.Images
import Harness.Proofs.BootInductStorageFirst
import Harness.Proofs.IrqReleaseSafety
import Harness.Proofs.BootBridge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Pipes
open Kernel.Spec.Guarantees.ProcessView
open _root_.JobChannel.Harness (Pipe chunkMax)
open Harness.Spec.Runtime

variable {r : KernelRun} {k n : Nat} {d : Pipe} {data : Bytes}

theorem record_live (r : KernelRun) (k n : Nat) (d : Pipe) :
    (record r k n d).lost = none ↔ Rings.live r.state k (index d) n := by
  induction n with
  | zero => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | succ n ih =>
    rw [record, Rings.live, ← ih]
    change (update _ _ _).lost = none ↔
      _ ∧ (slot r k (n + 1) d).allocated = true
    unfold update
    split
    · rename_i alive
      split
      · rename_i now
        exact ⟨fun _ => ⟨alive,now⟩,fun _ => rfl⟩
      · rename_i gone
        exact ⟨fun h => (by cases h),fun h => False.elim (gone h.2)⟩
    · rename_i lost
      exact ⟨fun eq => False.elim (lost eq), fun h => h.1⟩

theorem record_front (live : (record r k n d).lost = none) :
    (record r k n d).front = Rings.front r.state k (index d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := (record_live r k (n+1) d).mp live
    rw [Rings.live, ← record_live] at h
    have now : (slot r k (n+1) d).allocated = true := h.2
    rw [record, update, ite_eq_left h.1, ite_eq_left now, next_head, Rings.front, ← ih h.1]
    rfl

theorem record_step (step : Rings.Step r.state k n) (d : Pipe) :
    Preserves (record r k n d) (slot r k n d) (slot r k (n+1) d) := by
  have cont (h : (record r k n d).lost = none) (b : (slot r k (n+1) d).allocated = true) :
      Rings.live r.state k (index d) (n+1) :=
    ⟨(record_live r k n d).mp h,b⟩
  refine ⟨fun h b => step.bounded _ (cont h b), ?_⟩
  intro h b j hj
  have same := step.occupied _ (cont h b) j hj
  rw [← record_front h] at same
  exact same

theorem written_transfer :
    Rings.Transfer r.state k n (index d) true data ↔
      data ≠ [] ∧ written r k n d = data := by
  simp only [Rings.Transfer, Rings.live, ← record_live, ite_true]
  unfold written increase
  change (((record r k n d).lost = none ∧ (slot r k (n+1) d).allocated = true) ∧
    data ≠ [] ∧ _) ↔ _
  split
  · rename_i h
    rw [← record_front h.1]
    exact ⟨fun x => ⟨x.2.1,x.2.2.symm⟩,fun x => ⟨h,x.1,x.2.symm⟩⟩
  · rename_i h
    exact ⟨fun x => False.elim (h x.1),fun x => False.elim (x.1 x.2.symm)⟩

theorem read_transfer :
    Rings.Transfer r.state k n (index d) false data ↔
      data ≠ [] ∧ read r k n d = data := by
  simp only [Rings.Transfer, Rings.live, ← record_live, Bool.false_eq_true, ite_false]
  unfold read decrease
  change (((record r k n d).lost = none ∧ (slot r k (n+1) d).allocated = true) ∧
    data ≠ [] ∧ _) ↔ _
  split
  · rename_i h
    rw [← record_front h.1]
    exact ⟨fun x => ⟨x.2.1,x.2.2.symm⟩,fun x => ⟨h,x.1,x.2.symm⟩⟩
  · rename_i h
    exact ⟨fun x => False.elim (h x.1),fun x => False.elim (x.1 x.2.symm)⟩

private theorem delta (h : written r k n d ≠ [] ∨ read r k n d ≠ []) :
    Rings.changed r.state k n (index d) := by
  rcases h with h | h
  · obtain ⟨alive,now,lt,_⟩ := published h
    exact ⟨⟨(record_live r k n d).mp alive,now⟩,Nat.ne_of_lt lt⟩
  · obtain ⟨alive,now,lt,_⟩ := delivered h
    exact ⟨⟨(record_live r k n d).mp alive,now⟩,Nat.ne_of_gt lt⟩

private theorem one_lane (step : Rings.Step r.state k n)
    (h : written r k n d ≠ [] ∨ read r k n d ≠ []) (e : Pipe) (ne : d ≠ e) :
    written r k n e = [] ∧ read r k n e = [] := by
  have apart : index d ≠ index e := by
    cases d <;> cases e <;> first | exact absurd rfl ne | decide
  have quiet := fun h' => apart (step.single _ _ (delta h) (delta (d := e) h'))
  exact ⟨Classical.byContradiction fun w => quiet (.inl w),
    Classical.byContradiction fun u => quiet (.inr u)⟩

def Productive : Transfer → Prop
  | .idle => True
  | .send _ xs | .take _ xs => xs ≠ []

theorem event_of_step (step : Rings.Step r.state k n) :
    ∃ evt, Changes r k n evt ∧ Productive evt := by
  by_cases send : ∃ d, written r k n d ≠ []
  · obtain ⟨d,h⟩ := send
    refine ⟨.send d (written r k n d),?_,h⟩
    intro e
    by_cases same : d = e
    · subst e
      exact ⟨(ite_eq_left rfl).symm,(published h).2.2.2.2⟩
    · rw [Transfer.out, ite_eq_right same]
      exact one_lane step (.inl h) e same
  by_cases take : ∃ d, read r k n d ≠ []
  · obtain ⟨d,h⟩ := take
    refine ⟨.take d (read r k n d),?_,h⟩
    intro e
    by_cases same : d = e
    · subst e
      exact ⟨(delivered h).2.2.2.2,(ite_eq_left rfl).symm⟩
    · rw [Transfer.incoming, ite_eq_right same]
      exact one_lane step (.inr h) e same
  exact ⟨.idle,fun d => ⟨Classical.byContradiction fun h => send ⟨d,h⟩,
    Classical.byContradiction fun h => take ⟨d,h⟩⟩,trivial⟩

noncomputable def processTape (r : KernelRun) (k : Nat) : Tape := by
  classical
  exact fun n =>
    ⟨if h : Rings.Step r.state k n then Classical.choose (event_of_step (r := r) h)
     else .idle, decide (Low.NoIssue r (k+n))⟩

theorem processTape_passive :
    (processTape r k n).passive = true ↔ Low.NoIssue r (k+n) := by
  classical
  exact decide_eq_true_iff

theorem processTape_step (h : Rings.Step r.state k n) :
    Changes r k n (processTape r k n).event ∧ Productive (processTape r k n).event := by
  unfold processTape
  rw [dite_eq_left h]
  exact Classical.choose_spec (event_of_step (r := r) h)

theorem checked_of_journal (start : Open (r.state k).cpu.external)
    (h : Rings.Journal r.state k n) : Checked r k (processTape r k) n :=
  ⟨⟨start,fun i hi => record_step (r := r) (h i hi)⟩,
    fun i hi => (processTape_step (r := r) (h i hi)).1,
    fun _ _ => processTape_passive.mp⟩

open Kernel.Spec.Guarantees

end JobChannel.HTTPS.Agent.Pipes
