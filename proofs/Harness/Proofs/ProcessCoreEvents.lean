import Harness.Proofs.ProcessJournal
import Harness.Proofs.ControllerTransferReceipts

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform Kernel.Spec.Execution
open _root_.JobChannel.Harness (Pipe)
open Pipes (Tape Checked index)
variable {r : KernelRun} {k n i j t : Nat} {log : Tape} {d : Pipe}
  {wr : Bool} {data : Bytes} {who : Attribution} {s : Slot}

private theorem unique_actor (d : Pipe) (wr : Bool) :
    ∀ (i : Slot) (fd : Fin 32),
      Transport.endpoint i.val fd.val = (Pipes.object d wr).val + 1 →
      i = Pipes.actor d wr := by
  cases d <;> cases wr <;> decide +kernel

theorem endpoint_actor (kernel : Kernel) (cov : r.Covered j)
    (user : User r.state j s) (ep : ProcessView.Endpoint r.state s j (index d) wr) :
    s = Pipes.actor d wr := by
  have policy := ((((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 j cov).2.2.2.2.2.1 user.1)
  obtain ⟨slot,active,live,_⟩ := policy.1
  have eq : slot = s := Option.some.inj (active.symm.trans user.2)
  subst slot
  obtain ⟨boot,fd,o,_,⟨number,_⟩,kind,pipe⟩ := ep
  have topology : Transport.pipeChannelTopology link r.state j := policy.2.2.1
  have row := topology.2 s fd (.inl live)
  dsimp only at row
  rw [number, Nat.add_sub_cancel,kind,pipe] at row
  obtain ⟨_,_,_,obj,id⟩ := (row (Nat.succ_ne_zero _)).2.2 (by cases wr <;> decide) boot
  obtain ⟨f,h⟩ := id
  apply unique_actor d wr s f
  rw [h,obj]
  cases wr <;> rfl

theorem core_commit (ok : Checked r k log n) (lt : t < n) :
    Commit r.state k (k+t) (index d) d.writes data ↔
      data ≠ [] ∧ (log t).event.core d = data := by
  rw [Commit, Nat.add_sub_cancel_left, and_iff_right (Nat.le_add_right _ _)]
  unfold Pipes.Transfer.core
  cases dir : d.writes with
  | true => rw [Pipes.written_transfer, (ok.effect t lt d).1, ite_eq_left rfl]
  | false => rw [Pipes.read_transfer, (ok.effect t lt d).2, ite_eq_right (by decide)]

theorem packet_of_core {evt : Pipes.Transfer} (h : evt.core d ≠ []) :
    evt = Core.packet d (evt.core d) := by
  cases evt with
  | idle => cases d <;> exact False.elim (h rfl)
  | send e xs | take e xs =>
    cases e <;> cases d <;> first | rfl | exact False.elim (h rfl)

theorem commit_issuer (kernel : Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) (lt : t < n)
    (cm : Commit r.state k (k+t) (index d) wr data) :
    ∃ j, who (k+t) = (Pipes.actor d wr,k+j) ∧ j < t ∧
      Issuer large r.state k (k+t) (index d) wr data (Pipes.actor d wr) (k+j) := by
  have orig := hist.origin (k+t) (by omega) _ _ _ cm
  obtain ⟨s,u,eq⟩ : ∃ s u, who (k+t) = (s,u) := ⟨_,_,rfl⟩
  rw [eq] at orig
  change Issuer _ _ _ _ _ _ _ s u at orig
  obtain ⟨lo,hi⟩ := orig.order
  have actor := endpoint_actor kernel (cov.mono (show u ≤ k+n by omega))
    ⟨orig.call.1,orig.call.2.1⟩ orig.endpoint
  subst s
  refine ⟨u-k,?_,by omega,?_⟩
  · rw [Nat.add_sub_of_le lo,eq]
  · rw [Nat.add_sub_of_le lo]
    exact orig

theorem issuer (kernel : Kernel) (cov : r.Covered (k+n))
    (ok : Checked r k log n) (hist : PipeHistory who large r.state k (k+n))
    (lt : t < n) (event : (log t).event.core d ≠ []) :
    ∃ j, who (k+t) = (2,k+j) ∧ j < t ∧
      Issuer large r.state k (k+t) (index d) d.writes ((log t).event.core d) 2 (k+j) := by
  have cm := (core_commit ok lt).mpr ⟨event,rfl⟩
  have h := commit_issuer kernel cov hist lt cm
  rw [show Pipes.actor d d.writes = 2 by cases d <;> rfl] at h
  exact h

theorem since_user (kernel : Kernel) (cov : r.Covered (k+n))
    (ok : Checked r k log n) (hist : PipeHistory who large r.state k (k+n))
    (start : User r.state (k+i) 2) (lo : i ≤ t) (lt : t < n)
    (event : (log t).event.core d ≠ []) :
    ∃ j, who (k+t) = (2,k+j) ∧ i ≤ j ∧ j < t ∧
      Issuer large r.state k (k+t) (index d) d.writes ((log t).event.core d) 2 (k+j) := by
  obtain ⟨j,eq,hi,orig⟩ := issuer kernel cov ok hist lt event
  exact ⟨j,eq,Nat.le_of_not_gt (fun h =>
    orig.waiting (k+i) (by omega) (by omega) start),hi,orig⟩

theorem quiet (kernel : Kernel) (cov : r.Covered (k+n))
    (ok : Checked r k log n) (hist : PipeHistory who large r.state k (k+n))
    (start : i = 0 ∨ User r.state (k+i) 2) (lo : i ≤ j) (hi : j ≤ n)
    (none : ∀ u, i ≤ u → u < j → ¬ Call large r.state 2 (k+u)) :
    Core.Unobserved log i j := by
  refine ⟨lo,?_⟩
  intro t le lt d
  apply Classical.byContradiction
  intro event
  obtain ⟨u,_,before,orig⟩ := issuer kernel cov ok hist (Nat.lt_of_lt_of_le lt hi) event
  apply none u _ (Nat.lt_trans before lt) orig.call
  rcases start with rfl | user
  · exact Nat.zero_le _
  · exact Nat.le_of_not_gt fun h => orig.waiting (k+i) (by omega) (by omega) user

end JobChannel.HTTPS.Agent.ProcessCore
