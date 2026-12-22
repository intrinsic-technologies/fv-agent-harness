import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.PhysicalPublished
import Kernel.Proofs.PhysicalTx
import Kernel.Proofs.PhysicalProtected

namespace Kernel.Proofs.Refinement

open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport Kernel.Spec.Execution
open Kernel.Spec.PinnedKernel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace TransportHistory

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {lm : KernelLinkMap} {art : KernelArtifact} {j k nr : Nat}

private theorem firstEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    FirstUser (traceWith e sig b) k ↔ Checked.FirstUser (Checked.Execution.traceWith e sig b) k := by
  have states : ∀ t ≤ k, traceWith e sig b t = Checked.Execution.traceWith e sig b t :=
    fun _ le => h.state (cov.mono le)
  simp (config := { contextual := true }) (disch := omega) only [FirstUser, Checked.FirstUser, states]

private theorem pastEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    (∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3) ↔
    (∃ t ≤ k, (Checked.Execution.traceWith e sig b t).cpu.CPL = 3) := by
  refine exists_congr fun t => and_congr_right fun le => ?_
  rw [h.state (cov.mono le)]

private theorem originalEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) (i : Fin 16) :
    original lm (traceWith e sig b) k i ↔ original lm (Checked.Execution.traceWith e sig b) k i := by
  have states : ∀ t ≤ k, traceWith e sig b t = Checked.Execution.traceWith e sig b t :=
    fun _ le => h.state (cov.mono le)
  unfold original
  refine and_congr_right fun _ => exists_congr fun start => and_congr_right fun le => ?_
  simp (config := { contextual := true }) (disch := omega) only [FirstUser, states]

private theorem serviceEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    service lm (traceWith e sig b) k ↔ service lm (Checked.Execution.traceWith e sig b) k := by
  rw [service, service, originalEq h cov, h.state cov]

private theorem intactEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) (i : Fin 16) :
    notReplaced lm (traceWith e sig b) k i ↔ notReplaced lm (Checked.Execution.traceWith e sig b) k i := by
  have states : ∀ t < k, traceWith e sig b t = Checked.Execution.traceWith e sig b t :=
    fun _ lt => h.state (cov.mono (Nat.le_of_lt lt))
  simp (config := { contextual := true }) (disch := assumption) only [notReplaced, states]

private theorem pipeEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) (p : Nat) :
    bootPipe lm (traceWith e sig b) k p ↔ bootPipe lm (Checked.Execution.traceWith e sig b) k p := by
  have states : ∀ t ≤ k, traceWith e sig b t = Checked.Execution.traceWith e sig b t :=
    fun _ le => h.state (cov.mono le)
  unfold bootPipe
  refine and_congr_right fun _ => exists_congr fun start => and_congr_right fun le => ?_
  simp (config := { contextual := true }) (disch := omega) only [FirstUser, states]

private theorem topologyEq (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    pipeChannelTopology lm (traceWith e sig b) k ↔
      pipeChannelTopology lm (Checked.Execution.traceWith e sig b) k := by
  simp only [pipeChannelTopology, h.state cov, pipeEq (lm := lm) h cov,
    originalEq (lm := lm) h cov, intactEq (lm := lm) h cov]

private theorem syscall (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : request lm art (Checked.Execution.traceWith e sig b) j k nr) :
    request lm art (traceWith e sig b) j k nr := by
  obtain ⟨lt, entry, slot, num, body⟩ := src
  have call := cov.mono (Nat.le_of_lt lt)
  refine ⟨lt, ?_, (serviceEq h call).mpr slot, ?_, ?_⟩
  · unfold entered
    rw [h.state call, h.state (cov.mono lt)]
    exact entry
  · rw [h.state call]
    exact num
  · intro t lo hi
    rw [h.state (cov.mono hi), serviceEq h (cov.mono hi)]
    exact body t lo hi

private theorem retry (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : blockedRetry lm art (Checked.Execution.traceWith e sig b) k) :
    blockedRetry lm art (traceWith e sig b) k := by
  obtain ⟨role, j, d, lt, le, entry, slot, rest⟩ := src
  have call := cov.mono (Nat.le_trans (Nat.le_of_lt lt) le)
  refine ⟨(originalEq h cov _).mpr role, j, d, lt, le, ?_, (serviceEq h call).mpr slot, ?_⟩
  · unfold entered
    rw [h.state call, h.state (cov.mono (Nat.le_trans lt le))]
    exact entry
  · have states : ∀ t ≤ k, traceWith e sig b t = Checked.Execution.traceWith e sig b t :=
      fun _ hi => h.state (cov.mono hi)
    simpa (config := { contextual := true }) (disch := omega) only [states] using rest

private theorem denied (h : Match e sig b) (next : CoveredPrefix e sig b (k+1))
    (src : denial lm art (Checked.Execution.traceWith e sig b) k (Checked.Execution.CoveredPrefix e sig b)) :
    denial lm art (traceWith e sig b) k (CoveredPrefix e sig b) := by
  have cov := next.mono (Nat.le_succ k)
  intro i
  unfold entered
  rw [h.state cov, h.state next, serviceEq h cov]
  intro entry other num r lt resume
  rw [h.state resume]
  intro user slot pid absent
  apply src i entry other num r lt (h.covered.mp resume) user slot pid
  intro t lo hi
  rw [← h.state (resume.mono (Nat.le_of_lt hi))]
  exact absent t lo hi

private theorem copied (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : receiveCopy lm art (Checked.Execution.traceWith e sig b) k
      (fun n => storesAt e (Checked.Execution.steppedWith e sig b n)) (Checked.Execution.CoveredPrefix e sig b)) :
    receiveCopy lm art (traceWith e sig b) k (fun n => storesAt e (steppedWith e sig b n))
      (CoveredPrefix e sig b) := by
  unfold receiveCopy
  dsimp only
  rw [h.state cov]
  intro kernel pc lo hi
  obtain ⟨j, req, slot, dest, len, limit, writes⟩ := src kernel pc lo hi
  have call := cov.mono (Nat.le_of_lt req.1)
  refine ⟨j, syscall h cov req, slot, ?_, ?_, limit, ?_⟩
  · rw [h.state call]
    exact dest
  · rw [h.state call]
    exact len
  · intro t le next inside pa v store i addr
    have atStore := next.mono (Nat.le_succ t)
    rw [h.stepped atStore] at store
    rw [serviceEq h atStore]
    refine writes t le (h.covered.mp next) ?_ pa v store i addr
    intro r start stop
    rw [← h.state (atStore.mono stop)]
    exact inside r start stop

private theorem emitted (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : emissions (Checked.Execution.traceWith e sig b) (Checked.Execution.obsWith e sig b) k) :
    emissions (traceWith e sig b) (obsWith e sig b) k := by
  have sent : prefixEvents (fun j => (obsWith e sig b j).txFrames) k =
      prefixEvents (fun j => (Checked.Execution.obsWith e sig b j).txFrames) k :=
    Direct.PhysicalBoot.prefix_eq fun _ lt => congrArg StepObs.txFrames (h.obs (cov.mono lt))
  have submittedFrames : prefixEvents (fun j =>
        (Tx.txDoorbellWrites (obsWith e sig b j)).map fun ev =>
          submitted (traceWith e sig b j) ev.value.toNat) k =
      prefixEvents (fun j =>
        (Tx.txDoorbellWrites (Checked.Execution.obsWith e sig b j)).map fun ev =>
          submitted (Checked.Execution.traceWith e sig b j) ev.value.toNat) k := by
    apply Direct.PhysicalBoot.prefix_eq
    intro j lt
    rw [h.obs (cov.mono lt), h.state (cov.mono (Nat.le_of_lt lt))]
  unfold emissions
  rw [sent, submittedFrames]
  exact src

private theorem charged (h : Match e sig b) (cov : CoveredPrefix e sig b k) {len : Nat}
    (src : Tx.TxChargeWindow lm (Checked.Execution.traceWith e sig b) j k len) :
    Tx.TxChargeWindow lm (traceWith e sig b) j k len := by
  obtain ⟨fs, bs, paid⟩ := src
  exact ⟨fs, bs, h.charge cov paid⟩

private theorem published (h : Match e sig b) (next : CoveredPrefix e sig b (k+1))
    {ev : Ena.MmioWriteEvent}
    (src : publication lm art w (Checked.Execution.traceWith e sig b) (Checked.Execution.obsWith e sig b) k ev) :
    publication lm art w (traceWith e sig b) (obsWith e sig b) k ev := by
  have cov := next.mono (Nat.le_succ k)
  simp only [publication, h.state cov, h.obs next, h.publishedCount cov]
  obtain ⟨door, tail, id, flags, addr, ctrl, allowed, j, req, size, quiet, charge, bytes⟩ := src
  have call := cov.mono (Nat.le_of_lt req.1)
  refine ⟨door, tail, id, flags, addr, ctrl, allowed, j, syscall h cov req, ?_, ?_, charged h cov charge, ?_⟩
  · rw [h.state call]
    exact size
  · intro t lo hi
    rw [h.obs (cov.mono hi)]
    exact quiet t lo hi
  · rw [h.state call]
    intro i
    exact bytes ⟨i.val, by rw [← h.state cov]; exact i.isLt⟩

private theorem stored (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : ioStores lm art (Checked.Execution.traceWith e sig b) k
      (storesAt e (Checked.Execution.steppedWith e sig b k))) :
    ioStores lm art (traceWith e sig b) k (storesAt e (steppedWith e sig b k)) := by
  rw [h.stepped cov]
  intro pa v mem
  obtain ⟨descriptor, buffer, rx⟩ := src pa v mem
  refine ⟨?_, ?_, ?_⟩
  · intro lo hi
    obtain ⟨j, req, charge⟩ := descriptor lo hi
    refine ⟨j, syscall h cov req, ?_⟩
    rw [h.state (cov.mono (Nat.le_of_lt req.1))]
    exact charged h cov charge
  · intro lo hi
    obtain ⟨j, req⟩ := buffer lo hi
    exact ⟨j, syscall h cov req⟩
  · intro lo hi
    obtain ⟨j, req⟩ := rx lo hi
    exact ⟨j, syscall h cov req⟩

private theorem step (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (shield : CoveredPrefix e sig b (k+1) →
      Checked.Transport.protectedStep e (Checked.Execution.steppedWith e sig b k) →
      protectedStep e (steppedWith e sig b k))
    (src : Checked.Transport.stepObligation lm art w e
      (Checked.Execution.traceWith e sig b) (Checked.Execution.obsWith e sig b)
      (Checked.Execution.steppedWith e sig b) (fun n => storesAt e (Checked.Execution.steppedWith e sig b n))
      k (Checked.Execution.CoveredPrefix e sig b)) :
    stepObligation lm art w e (traceWith e sig b) (obsWith e sig b)
      (steppedWith e sig b) (fun n => storesAt e (steppedWith e sig b n)) k (CoveredPrefix e sig b) := by
  obtain ⟨init, frames, bytes, sent, receive, user, access, transition⟩ := src
  refine ⟨?_, ?_, ?_, emitted h cov sent, copied h cov receive, ?_, ?_, ?_⟩
  · intro start
    simpa only [initialTopology, serviceEq (lm := lm) h cov, originalEq (lm := lm) h cov,
      h.state cov] using init ((firstEq h cov).mp start)
  · rw [h.state cov]
    exact frames
  · rw [h.state cov]
    exact bytes
  · simpa only [h.state cov, serviceEq (lm := lm) h cov, originalEq (lm := lm) h cov,
      intactEq (lm := lm) h cov, topologyEq (lm := lm) h cov] using user
  · intro past
    rcases access ((pastEq h cov).mp past) with current | ⟨j, nr, req⟩ | parked | ⟨gap, safe⟩
    · left
      rw [serviceEq h cov, h.state cov]
      exact current
    · exact Or.inr (Or.inl ⟨j, nr, syscall h cov req⟩)
    · exact Or.inr (Or.inr (Or.inl (retry h cov parked)))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, fun next => shield next (safe (h.covered.mp next))⟩))
      rw [h.stepped cov]
      exact gap
  · intro next
    obtain ⟨fc, bc, auth, pub, deny, stable, io⟩ := transition (h.covered.mp next)
    refine ⟨?_, ?_, h.authority next auth, ?_, denied h next deny, ?_, ?_⟩
    · rw [h.state cov, h.state next]
      exact fc
    · rw [h.state cov, h.state next]
      exact bc
    · intro ev mem
      rw [h.obs next] at mem
      exact published h next (pub ev mem)
    · rw [h.state cov, h.state next, h.obs next]
      exact stable
    · intro past
      obtain ⟨writes, door⟩ := io ((pastEq h cov).mp past)
      refine ⟨stored h cov writes, ?_⟩
      rw [h.obs next, h.state cov]
      intro ev mem offset
      obtain ⟨pc, j, req⟩ := door ev mem offset
      exact ⟨pc, j, syscall h cov req⟩

end TransportHistory

variable [Kernel.Proofs.NetworkConfig]

theorem Replays.transport (p : Replays) (ref : Checked.selectedNetworkTransportIsolation) :
    selectedNetworkTransportIsolation := by
  intro sig
  refine ⟨(ref sig).1, ?_⟩
  intro w e b hb
  obtain ⟨fc, bc, checked⟩ := (ref sig).2 w e b hb
  refine ⟨fc, bc, ?_⟩
  intro k cov
  have h : Match e sig b := p.matchRun hb
  exact TransportHistory.step h cov (p.protectedStep hb) (checked k (h.covered.mp cov))

end Kernel.Proofs.Refinement
