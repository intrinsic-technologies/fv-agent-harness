import Harness.Proofs.ProcessToolsVisits
import Harness.Proofs.ProcessToolsLaunch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessResults
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Harness.Spec.Runtime

variable {r : KernelRun} {k n t j l : Nat} {who : Attribution} {data : Bytes}

abbrev resultPipe := Pipes.index _root_.JobChannel.Harness.Pipe.result

private theorem commit_iff :
    Commit r.state k (k+t) resultPipe true data ↔
      data ≠ [] ∧ Pipes.written r k t .result = data := by
  rw [Commit,Nat.add_sub_cancel_left,and_iff_right (Nat.le_add_right _ _),Pipes.written_transfer]

private theorem quiet (le : j ≤ l)
    (none : ∀ u, j ≤ k+u → k+u < l → ∀ xs, ¬ Commit r.state k (k+u) resultPipe true xs) :
    Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  suffices all : ∀ v, j-k ≤ v → v ≤ l-k →
      Pipes.sent r k v .result = Pipes.sent r k (j-k) .result from
    all _ (by omega) (Nat.le_refl _)
  intro v hv
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
  clear hv
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro endp
    have empty : Pipes.written r k (j-k+d) .result = [] := by
      apply Classical.byContradiction
      intro nonempty
      exact none (j-k+d) (by omega) (by omega) _ (commit_iff.mpr ⟨nonempty,rfl⟩)
    rw [Nat.add_succ,Pipes.sent_next,empty,List.append_nil,ih (by omega)]

variable (kernel : Kernel) (cov : r.Covered (k+n))
  (history : PipeHistory who large r.state k (k+n))
include kernel cov history

theorem sent_first (hi : j ≤ k+n) (first : FirstVisit r.state 1 j) :
    Pipes.sent r k (j-k) .result = [] := by
  have none : ∀ u, 0 ≤ k+u → k+u < j → ∀ xs, ¬ Commit r.state k (k+u) resultPipe true xs := by
    intro u _ lt xs cm
    obtain ⟨h,_,_,src⟩ := ProcessCore.commit_issuer (d := .result) (wr := true)
      kernel cov history (show u < n by omega) cm
    exact first.2 _ (by omega) ⟨src.call.1,src.call.2.1⟩
  rw [quiet (Nat.zero_le _) none,Nat.zero_sub]
  rfl

theorem issued_here (visit : User r.state j 1) (away : Away r.state 1 j l)
    (hi : l ≤ k+n) (lo : j ≤ k+t) (lt : k+t < l)
    (cm : Commit r.state k (k+t) resultPipe true data) :
    who (k+t) = (1,j) ∧ Issuer large r.state k (k+t) resultPipe true data 1 j := by
  obtain ⟨h,id,_,src⟩ := ProcessCore.commit_issuer (d := .result) (wr := true)
    kernel cov history (show t < n by omega) cm
  have eq : k+h = j := by
    rcases Nat.lt_trichotomy (k+h) j with a | b | c
    · exact False.elim (src.waiting _ a (by omega) visit)
    · exact b
    · exact False.elim (away _ c (by omega) ⟨src.call.1,src.call.2.1⟩)
  rw [eq] at id src
  exact ⟨id,src⟩

theorem sent_same (visit : User r.state j 1) (away : Away r.state 1 j l)
    (le : j ≤ l) (hi : l ≤ k+n)
    (other : Call large r.state 1 j → ProcessView.Endpoint r.state 1 j resultPipe true →
      nr r.state j = 1 ∨ nr r.state j = 3 → False) :
    Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  apply quiet le
  intro u lo lt xs cm
  have src := (issued_here kernel cov history visit away hi lo lt cm).2
  exact other src.call src.endpoint (src.operation.imp_left And.left)

theorem sent_once (visit : User r.state j 1) (away : Away r.state 1 j l)
    (hi : l ≤ k+n) (op : nr r.state j = 1) (lt : t < l)
    (cm : Commit r.state k t resultPipe true data) (id : who t = (1,j))
    (src : Issuer large r.state k t resultPipe true data 1 j) :
    Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result ++ data := by
  have jt := src.order.2
  have kt := cm.1
  have unique : ∀ u, j ≤ k+u → k+u < l → ∀ ys,
      Commit r.state k (k+u) resultPipe true ys → t = k+u := by
    intro u lo stop ys later
    have same := (issued_here kernel cov history visit away hi lo stop later).1
    exact history.once t (by omega) _ (by omega) resultPipe true data ys 1 j cm later id same op
  have pre := quiet (r := r) (k := k) (Nat.le_of_lt jt)
    (fun u lo endp ys h => (Nat.ne_of_lt endp) (unique u lo (by omega) ys h).symm)
  have post := quiet (r := r) (k := k) (j := t+1) lt
    (fun u lo endp ys h => (Nat.ne_of_lt lo) (unique u (by omega) endp ys h))
  rw [post,show t+1-k = t-k+1 by omega,Pipes.sent_next,(Pipes.written_transfer.mp cm.2).2,pre]

omit kernel cov history in
theorem copied_eq {xs : Bytes} (copy : Copied r.state 1 j t resultPipe true data)
    (len : xs.length = min (r.state j).cpu.GPR[2].toNat Rings.capacity)
    (buffer : BytesAt (r.state j) 1 (r.state j).cpu.GPR[6].toNat xs) :
    data = xs := by
  have size := copy.1.trans len.symm
  apply List.ext_getElem size
  intro i hi hj
  obtain ⟨_,_,wa,rd⟩ := copy.2 i hi
  obtain ⟨_,_,wb,rd'⟩ := buffer i hj
  rw [ProcessTools.physical wa wb] at rd
  exact Option.some.inj (rd.symm.trans rd')

def Published (r : KernelRun) (k n j : Nat) : Prop :=
  ∃ t < k+n, ∃ data, Commit r.state k t resultPipe true data ∧
    Issuer large r.state k t resultPipe true data 1 j

theorem at_commit (P : Bytes → Prop) (empty : P [])
    (issue : ∀ j, k ≤ j → j < k+n → Call large r.state 1 j →
      ProcessView.Endpoint r.state 1 j resultPipe true → nr r.state j = 1 ∨ nr r.state j = 3 →
      Published r k n j →
      nr r.state j = 1 ∧ ∀ xs : Bytes, xs.length = min (r.state j).cpu.GPR[2].toNat Rings.capacity →
        BytesAt (r.state j) 1 (r.state j).cpu.GPR[6].toNat xs →
        P (Pipes.sent r k (j-k) .result ++ xs)) :
    P (Pipes.sent r k n .result) := by
  suffices every : ∀ m ≤ n, P (Pipes.sent r k m .result) from every n (Nat.le_refl _)
  intro m
  induction m with
  | zero => exact fun _ => empty
  | succ m ih =>
    intro hi
    by_cases no : Pipes.written r k m .result = []
    · rw [Pipes.sent_next,no,List.append_nil]
      exact ih (by omega)
    have cm := commit_iff.mpr ⟨no,rfl⟩
    obtain ⟨h,id,lt,src⟩ := ProcessCore.commit_issuer (d := .result) (wr := true)
      kernel cov history (show m < n from hi) cm
    obtain ⟨op,post⟩ := issue (k+h) src.order.1 (by omega) src.call src.endpoint
      (src.operation.imp_left And.left) ⟨k+m,by omega,_,cm,src⟩
    have copy : Copied r.state 1 (k+h) (k+m) resultPipe true (Pipes.written r k m .result) :=
      (src.operation.resolve_right (by change nr r.state (k+h) ≠ 3; omega)).2
    have eq := sent_once kernel cov history ⟨src.call.1,src.call.2.1⟩ src.waiting
      (by omega) op (Nat.lt_succ_self _) cm id src
    rw [Nat.add_assoc,Nat.add_sub_cancel_left] at eq
    rw [eq]
    exact post _ copy.1 copy.2

end JobChannel.HTTPS.Agent.ProcessResults
