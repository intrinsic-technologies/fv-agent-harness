import Harness.Proofs.ProcessTransportHighWritesSpec
import Harness.Proofs.ProcessTransportHighSysRecordSpec
import Harness.Proofs.Guarantees.OnlineHistorySentSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys

open JobChannel.Gate
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Proofs.ServiceObservable.OnlineHistory (SentQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n i j m u : Nat} {who : Attribution}
  {p : Code.Port} {s : Slot.CPU} {xs : Bytes}

private theorem unchanged (le : i ≤ m)
    (none : ∀ v, i ≤ v → v < m → ∀ ys,
      ¬ Commit r.state k (k+v) (Pipes.index .reply) true ys) :
    Pipes.sent r k m .reply = Pipes.sent r k i .reply := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => rfl
  | succ d ih =>
    have empty : Pipes.written r k (i+d) .reply = [] := by
      apply Classical.byContradiction
      intro written
      apply none (i+d) (by omega) (by omega) (Pipes.written r k (i+d) .reply)
      rw [Commit,Nat.add_sub_cancel_left,Pipes.written_transfer]
      exact ⟨Nat.le_add_right _ _,written,rfl⟩
    rw [Nat.add_succ,Pipes.sent_next,empty,List.append_nil]
    exact ih (fun v lo lt => none v lo (by omega))

private theorem scalarWrite (req : Request p s) (fd : p.fd = 1)
    (atIssue : Boundary r j s) : nr r.state j = scalar true := by
  have reg : gpr s 0 = (r.state j).cpu.GPR[0] := atIssue.agree.regs.gpr ⟨0,by decide⟩
  exact congrArg BitVec.toNat (reg.symm.trans (req.number.trans fd))

private theorem attributed (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) (user : User r.state (k+i) 0)
    (tries : Retries r (k+i) j s) (away : Away r.state 0 j (k+m)) (bound : m ≤ n)
    (lo : i ≤ u) (lt : u < m)
    (cm : Commit r.state k (k+u) (Pipes.index .reply) true xs) :
    who (k+u) = (0,j) ∧ Issuer large r.state k (k+u) (Pipes.index .reply) true xs 0 j := by
  obtain ⟨h,id,earlier,src⟩ := ProcessCore.commit_issuer (d := .reply) (wr := true)
    kernel cov hist (Nat.lt_of_lt_of_le lt bound) cm
  have visit : User r.state (k+h) 0 := ⟨src.call.1,src.call.2.1⟩
  have after : k+i ≤ k+h :=
    Nat.le_of_not_gt fun old => src.waiting _ old (by omega) user
  have eq : k+h = j := by
    rcases Nat.lt_trichotomy (k+h) j with before | same | later
    · exact False.elim ((tries.prior _ after before visit).2 src.call)
    · exact same
    · exact False.elim (away _ later (by omega) visit)
  rw [eq] at id src
  exact ⟨id,src⟩

private theorem sentOnce (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) (user : User r.state (k+i) 0)
    (tries : Retries r (k+i) j s) (away : Away r.state 0 j (k+m)) (bound : m ≤ n)
    (op : nr r.state j = scalar true) (lo : k+i ≤ u) (lt : u < k+m)
    (cm : Commit r.state k u (Pipes.index .reply) true xs) (id : who u = (0,j)) :
    Pipes.sent r k m .reply = Pipes.sent r k i .reply ++ xs := by
  have unique : ∀ v, i ≤ v → v < m → ∀ ys,
      Commit r.state k (k+v) (Pipes.index .reply) true ys → u = k+v := by
    intro v start stop ys other
    have matchIssue := (attributed kernel cov hist user tries away bound start stop other).1
    exact hist.once u (by omega) (k+v) (by omega) (Pipes.index .reply) true xs ys 0 j
      cm other id matchIssue op
  have before := unchanged (r := r) (k := k) (i := i) (m := u-k) (by omega)
    (fun v a b ys other => (Nat.ne_of_gt (show k+v < u by omega)) (unique v a (by omega) ys other))
  have after := unchanged (r := r) (k := k) (i := u-k+1) (m := m) (by omega)
    (fun v a b ys other => (Nat.ne_of_lt (show u < k+v by omega)) (unique v (by omega) b ys other))
  rw [after,Pipes.sent_next,(Pipes.written_transfer.mp cm.2).2,before]

theorem writes (quiet : SentQuiet) (record : WriteRecord) (pending : PendingWrite) : Writes := by
  constructor
  · intro r k t i m hor view user le bound none
    obtain ⟨who,hist,_⟩ := view.pipes
    have cov : r.Covered (k+(t-k)) := by
      rw [Nat.add_sub_of_le (show k ≤ t by omega)]
      exact hor.cov
    exact quiet (r := r) hor.kernel cov hist le (by omega) user none
  · intro r k t i p s xs hor view user req fd stop resident size
    obtain ⟨j,hi,tries,away⟩ := stop
    have start := tries.order
    have cut : k+(t-k) = t := Nat.add_sub_of_le (by omega)
    have gap : Away r.state 0 j (k+(t-k)) := by rw [cut]; exact away
    have cov : r.Covered (k+(t-k)) := by rw [cut]; exact hor.cov
    obtain ⟨who,hist,_⟩ := view.pipes
    by_cases found : ∃ u, i ≤ u ∧ u < t-k ∧ ∃ ys,
        Commit r.state k (k+u) (Pipes.index .reply) true ys
    · obtain ⟨u,lo,lt,ys,cm⟩ := found
      obtain ⟨id,src⟩ := attributed hor.kernel cov hist user tries gap (Nat.le_refl _) lo lt cm
      exact ⟨ys,sentOnce hor.kernel cov hist user tries gap (Nat.le_refl _)
        (scalarWrite req fd tries.here) (by omega) (by omega) cm id,
        pending req fd tries src resident size⟩
    · refine ⟨[],?_,List.nil_prefix⟩
      rw [List.append_nil]
      exact unchanged (by omega) fun u lo lt ys cm => found ⟨u,lo,lt,ys,cm⟩
  · intro r k t i m p s b bs hor first view user req fd ret
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le
      (Nat.le_trans (Nat.le_add_right k m) ret.bound)
    obtain ⟨who,hist,j,tries,back,outcome⟩ := record hor first view req fd ret
    have bound : m ≤ n := Nat.le_of_add_le_add_left ret.bound
    have start := tries.order
    rcases outcome with ⟨empty,none⟩ | ⟨u,lo,lt,cm,id⟩
    · rw [empty,List.append_nil]
      have later := ret.later
      refine unchanged (by omega) ?_
      intro v a c ys cm
      exact none (k+v) (by omega) ys cm
        (attributed hor.kernel hor.cov hist user tries back.next.away bound a c cm).1
    · exact sentOnce hor.kernel hor.cov hist user tries back.next.away bound
        (scalarWrite req fd tries.here) (by omega) lt cm id

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
