import Harness.Proofs.ProcessWorkspaceSession
import Harness.Proofs.ProcessToolFds
import Harness.Proofs.ProcessToolsAccepted
import Harness.Proofs.ProcessWorkRunChildSpec

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Harness.Proofs.ProcessWorkspace.Visits
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Away Endpoint nr)
open ProcessToolFiles (mem_fileCalls endpoint_pipe)

variable {r : KernelRun} {k n m i j l : Nat} {p : Fin 16} {f : Frame}

def ParentOnly (r : KernelRun) (k n i : Nat) : Prop :=
  ∀ {j p}, (j,p) ∈ rows r k n (i+1) → p = 1

theorem mem_rows :
    (j,p) ∈ rows r k n (i+1) ↔
      (j,p) ∈ ToolIO.fileCalls r k n ∧ (ToolIO.frames r k (j-k)).length = i+1 := by
  simp only [rows,List.mem_filter,beq_iff_eq,rank]

theorem earlier (le : m ≤ n) (hit : (j,p) ∈ rows r k m (i+1)) :
    (j,p) ∈ rows r k n (i+1) := by
  obtain ⟨member,eq⟩ := mem_rows.mp hit
  obtain ⟨lo,hi,rest⟩ := mem_fileCalls.mp member
  exact mem_rows.mpr ⟨mem_fileCalls.mpr ⟨lo,by omega,rest⟩,eq⟩

theorem parentOnly {a : Tools.Action} (children : ProcessWorkRun.ChildCalls r k n)
    (seen : (ToolIO.frames r k n)[i]? = some f) (prepare : Tools.prepare f = some a)
    (direct : a.tool ≠ .run) : ParentOnly r k n i := by
  intro h q hit
  apply Classical.byContradiction
  intro child
  obtain ⟨member,ranked⟩ := mem_rows.mp hit
  obtain ⟨d,g,b,accepted,run⟩ := children member child
  have di := Nat.succ.inj (accepted.1.1.symm.trans ranked)
  subst d
  have hi := (mem_fileCalls.mp member).2.1
  have gf := Option.some.inj
    ((ProcessTools.current_at_cut accepted.1 (Nat.le_of_lt hi)).symm.trans seen)
  subst g
  have ba := Option.some.inj (accepted.2.1.symm.trans prepare)
  exact direct (ba ▸ run)

private theorem rows_step :
    rows r k (m+1) (i+1) = rows r k m (i+1) ∨
    ∃ p, rows r k (m+1) (i+1) = rows r k m (i+1) ++ [(k+m,p)] := by
  have step (f : Nat → Option Row) (keep : Row → Bool)
      (time : ∀ x, f m = some x → x.1 = k+m) :
      ((List.range (m+1)).filterMap f).filter keep = ((List.range m).filterMap f).filter keep ∨
      ∃ p : Fin 16, ((List.range (m+1)).filterMap f).filter keep =
        ((List.range m).filterMap f).filter keep ++ [(k+m,p)] := by
    rw [List.range_succ,List.filterMap_append,List.filter_append]
    cases last : f m with
    | none =>
      left
      rw [List.filterMap_cons_none last,List.filterMap_nil,List.filter_nil,List.append_nil]
    | some x =>
      rw [List.filterMap_cons_some last,List.filterMap_nil,List.filter_cons,List.filter_nil]
      split
      · exact .inr ⟨x.2,by rw [← time x last]⟩
      · exact .inl (List.append_nil _)
  unfold rows ToolIO.fileCalls
  apply step
  intro x hit
  obtain ⟨p,_,issued⟩ := Option.bind_eq_some_iff.mp hit
  split at issued
  · obtain rfl := Option.some.inj issued
    rfl
  · contradiction

theorem rows_same (lo : k ≤ j) (le : j ≤ l) (hi : l ≤ k+n)
    (absent : ∀ h p, j ≤ h → h < l → (h,p) ∉ rows r k n (i+1)) :
    rows r k (l-k) (i+1) = rows r k (j-k) (i+1) := by
  suffices all : ∀ d, j-k ≤ d → d ≤ l-k →
      rows r k d (i+1) = rows r k (j-k) (i+1) from all _ (by omega) (Nat.le_refl _)
  intro d start
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le start
  clear start
  induction b with
  | zero => exact fun _ => rfl
  | succ b ih =>
    intro bound
    rw [Nat.add_succ]
    rcases rows_step (r := r) (k := k) (m := j-k+b) (i := i) with same | ⟨p,more⟩
    · exact same.trans (ih (by omega))
    · have hit : (k+(j-k+b),p) ∈ rows r k (j-k+b+1) (i+1) := by
        rw [more]
        exact List.mem_append_right _ List.mem_cons_self
      exact (absent _ p (by omega) (by omega) (earlier (by omega) hit)).elim

theorem rows_issue (lo : k ≤ j) (current : ToolIO.Current r k j i f)
    (call : Call large r.state 1 j) (file : ToolIO.FileNumber (r.state j) 1) :
    rows r k (j+1-k) (i+1) = rows r k (j-k) (i+1) ++ [(j,1)] := by
  have hit : (j,1) ∈ rows r k (j-k+1) (i+1) :=
    mem_rows.mpr ⟨mem_fileCalls.mpr ⟨lo,by omega,call,.inl rfl,file⟩,current.1⟩
  have fresh : (j,1) ∉ rows r k (j-k) (i+1) := by
    intro old
    have bound := (mem_fileCalls.mp (mem_rows.mp old).1).2.1
    omega
  rw [show j+1-k = j-k+1 by omega]
  rcases rows_step (r := r) (k := k) (m := j-k) (i := i) with same | ⟨p,more⟩
  · exact (fresh (same ▸ hit)).elim
  · rw [more] at hit
    have eq := List.mem_singleton.mp ((List.mem_append.mp hit).resolve_left fresh)
    rw [more,← eq]

theorem ParentOnly.away (parent : ParentOnly r k n i) (lo : k ≤ j)
    (lt : j < l) (hi : l ≤ k+n) (away : Away r.state 1 j l) :
    rows r k (l-k) (i+1) = rows r k (j+1-k) (i+1) := by
  apply rows_same (j := j+1) (by omega) lt hi
  intro h p start stop hit
  obtain rfl := parent hit
  have entry := (mem_fileCalls.mp (mem_rows.mp hit).1).2.2.1
  exact away h start stop ⟨entry.1,entry.2.1⟩

theorem ParentOnly.quiet (parent : ParentOnly r k n i) (lo : k ≤ j)
    (le : j ≤ l) (hi : l ≤ k+n) (away : Away r.state 1 j l)
    (miss : ¬ Call large r.state 1 j) :
    rows r k (l-k) (i+1) = rows r k (j-k) (i+1) := by
  apply rows_same lo le hi
  intro h p start stop hit
  obtain rfl := parent hit
  have entry := (mem_fileCalls.mp (mem_rows.mp hit).1).2.2.1
  rcases Nat.eq_or_lt_of_le start with rfl | after
  · exact miss entry
  · exact away h after stop ⟨entry.1,entry.2.1⟩

theorem file_not_read {q : ProcessView.Rings.Pipe} (file : ToolIO.FileNumber (r.state j) 1)
    (endp : Endpoint r.state 1 j q false)
    (read : nr r.state j = 0 ∨ nr r.state j = 2) : False := by
  have pipe := endpoint_pipe (r := r) endp
  unfold ToolIO.FileNumber at file
  unfold nr at read
  rcases file with path | special | desc | dup
  · omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at special
    omega
  · exact desc.2 pipe
  · omega

end Harness.Proofs.ProcessWorkspace.Visits
