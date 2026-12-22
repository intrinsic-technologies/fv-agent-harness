import Harness.Proofs.ProcessJournal
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessTools
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Harness.Spec.Runtime

variable {r : KernelRun} {k n t j l : Nat} {who : Attribution} {data : Bytes}

private abbrev cmd := Pipes.index _root_.JobChannel.Harness.Pipe.command

def CommandIssues (r : KernelRun) (k n : Nat) (who : Attribution) : Prop :=
  ∀ u < n, ∀ xs, Commit r.state k (k+u) cmd false xs →
    ∃ h, who (k+u) = (1,k+h) ∧ h < u ∧
      Issuer large r.state k (k+u) cmd false xs 1 (k+h)

private theorem commit_iff :
    Commit r.state k (k+t) cmd false data ↔
      data ≠ [] ∧ Pipes.read r k t .command = data := by
  rw [Commit,Nat.add_sub_cancel_left,and_iff_right (Nat.le_add_right _ _),Pipes.read_transfer]

private theorem quiet (le : j ≤ l)
    (none : ∀ u, j ≤ k+u → k+u < l → ∀ xs, ¬ Commit r.state k (k+u) cmd false xs) :
    Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command := by
  suffices all : ∀ v, j-k ≤ v → v ≤ l-k →
      Pipes.taken r k v .command = Pipes.taken r k (j-k) .command from
    all _ (by omega) (Nat.le_refl _)
  intro v hv
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
  clear hv
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro endp
    have empty : Pipes.read r k (j-k+d) .command = [] := by
      apply Classical.byContradiction
      intro nonempty
      exact none (j-k+d) (by omega) (by omega) _ (commit_iff.mpr ⟨nonempty,rfl⟩)
    rw [Nat.add_succ,Pipes.taken_next,empty,List.append_nil,ih (by omega)]

theorem taken_first (owns : CommandIssues r k n who)
    (hi : j ≤ k+n) (first : FirstVisit r.state 1 j) :
    Pipes.taken r k (j-k) .command = [] := by
  have none : ∀ u, 0 ≤ k+u → k+u < j → ∀ xs, ¬ Commit r.state k (k+u) cmd false xs := by
    intro u _ lt xs read
    obtain ⟨h,_,_,src⟩ := owns u (by omega) xs read
    exact first.2 _ (by omega) ⟨src.call.1,src.call.2.1⟩
  rw [quiet (Nat.zero_le _) none,Nat.zero_sub]
  rfl

theorem issued_here (owns : CommandIssues r k n who)
    (visit : User r.state j 1) (away : Away r.state 1 j l) (hi : l ≤ k+n)
    (lo : j ≤ k+t) (lt : k+t < l) (read : Commit r.state k (k+t) cmd false data) :
    who (k+t) = (1,j) ∧ Issuer large r.state k (k+t) cmd false data 1 j := by
  obtain ⟨h,id,_,src⟩ := owns t (by omega) data read
  have eq : k+h = j := by
    rcases Nat.lt_trichotomy (k+h) j with a | b | c
    · exact False.elim (src.waiting _ a (by omega) visit)
    · exact b
    · exact False.elim (away _ c (by omega) ⟨src.call.1,src.call.2.1⟩)
  rw [eq] at id src
  exact ⟨id,src⟩

theorem taken_same (owns : CommandIssues r k n who)
    (visit : User r.state j 1) (away : Away r.state 1 j l) (le : j ≤ l) (hi : l ≤ k+n)
    (other : Call large r.state 1 j → ProcessView.Endpoint r.state 1 j cmd false →
      nr r.state j = 0 ∨ nr r.state j = 2 → False) :
    Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command := by
  apply quiet le
  intro u lo lt xs read
  have src := (issued_here owns visit away hi lo lt read).2
  exact other src.call src.endpoint (src.operation.imp_left And.left)

theorem taken_read (owns : CommandIssues r k n who)
    (history : PipeHistory who large r.state k (k+n))
    (next : Next r.state 1 j l) (hi : l ≤ k+n)
    (nr0 : nr r.state j = 0) (res : PipeResult who large r.state k 1 j l cmd false) :
    let taken := Pipes.taken r k (j-k) .command
    let now := Pipes.taken r k (l-k) .command
    let va := (r.state j).cpu.GPR[6].toNat
    (now = taken ∧ NoTransfer r.state 1 j l cmd false ∧ Unchanged 1 (r.state j) (r.state l)) ∨
      ∃ xs, xs ≠ [] ∧ now = taken ++ xs ∧
        (r.state l).cpu.GPR[0].toNat = xs.length ∧ xs.length ≤ (r.state j).cpu.GPR[2].toNat ∧
        Frame 1 (r.state j) (r.state l) (Buffer (r.state j) 1 va xs.length) ∧
        BytesAt (r.state l) 1 va xs := by
  rcases res with ⟨err,unchanged,none⟩ | ⟨t,tl,xs,cm,id,src,copy,count,frame,bytes⟩
  · left
    refine ⟨quiet (Nat.le_of_lt next.order) ?_,err,unchanged⟩
    intro u lo lt data read
    exact none _ lt _ read (issued_here owns next.start next.away hi lo lt read).1
  right
  have jt := src.order.2
  have kt := cm.1
  have unique : ∀ u, j ≤ k+u → k+u < l → ∀ ys, Commit r.state k (k+u) cmd false ys → t = k+u := by
    intro u lo lt ys read
    have same := (issued_here owns next.start next.away hi lo lt read).1
    exact history.once t (by omega) _ (by omega) cmd false xs ys 1 j cm read id same nr0
  have pre := quiet (r := r) (k := k) (Nat.le_of_lt jt)
    (fun u lo lt ys h => (Nat.ne_of_lt lt) (unique u lo (by omega) ys h).symm)
  have post := quiet (r := r) (k := k) (j := t+1) tl
    (fun u lo lt ys h => (Nat.ne_of_lt lo) (unique u (by omega) lt ys h))
  have read := Pipes.read_transfer.mp cm.2
  refine ⟨xs,read.1,?_,count,?_,frame,bytes rfl⟩
  · rw [post,show t+1-k = t-k+1 by omega,Pipes.taken_next,read.2,pre]
  · have size : xs.length = min (min (r.state j).cpu.GPR[2].toNat Rings.capacity)
        (Rings.count r.state t cmd) := copy.1
    rw [size]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)

end JobChannel.HTTPS.Agent.ProcessTools
