import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.Checked.Ingress
import Kernel.Proofs.Checked.Memory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement

open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PinnedKernel
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem Replays.interruptSafety (p : Replays)
    (ref : Checked.InterruptSafety Kernel.Proofs.selectedKernel) : InterruptSafety Kernel.Proofs.selectedKernel := by
  intro w e hw he
  obtain ⟨b, boot, safe⟩ := ref w e hw he
  refine ⟨b, boot, ?_⟩
  intro sig
  have h : Match e sig b := p.matchRun (w := w) ⟨hw, he, boot⟩
  constructor
  · intro k cov
    rw [h.stepped cov]

    rcases (safe sig).1 k (h.covered.mp cov) with ret | gap
    · exact Or.inl ((next_iff_raw e _).mpr ((Checked.Execution.next_iff_raw e _).mp ret))
    · exact Or.inr gap
  · intro k cov
    rw [h.state cov, h.stepped cov]
    exact (safe sig).2 k (h.covered.mp cov)

private theorem Replays.interruptMasking (p : Replays)
    (ref : Checked.InterruptMasking Kernel.Proofs.selectedKernel) : InterruptMasking Kernel.Proofs.selectedKernel := by
  intro w e sig b hb k cov
  have h : Match e sig b := p.matchRun hb
  rw [h.state cov]
  exact ref w e sig b hb k (h.covered.mp cov)

omit [Kernel.Proofs.NetworkConfig] in
private theorem Match.checkedDelivery {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {k : Nat} (h : Match e sig b) (cov : CoveredPrefix e sig b (k + 1))
    (del : NmiDeliveredAt e sig b k) : Checked.NmiDeliveredAt e sig b k := by
  unfold NmiDeliveredAt at del
  rw [h.state (cov.mono (Nat.le_succ k)), h.state cov] at del
  exact del

theorem Replays.interrupts (p : Replays)
    (ref : Checked.InterruptRobustness Kernel.Proofs.selectedKernel awsInterruptProfile)
    (egress : selectedEgressContainment) :
    InterruptRobustness Kernel.Proofs.selectedKernel awsInterruptProfile := by
  refine ⟨ref.wellFormed, p.interruptSafety ref.safety, egress.networkEgress,
    egress.transmitAuthority, p.interruptMasking ref.masking, ?_, ?_, ?_⟩
  · intro w e sig b hb k cov del
    have h : Match e sig b := p.matchRun hb
    unfold NmiOnStackAt
    rw [h.state cov]
    exact ref.nmiOnOwnStack w e sig b hb k (h.covered.mp cov) (h.checkedDelivery cov del)
  · intro w e sig b hb k cov
    dsimp only
    intro del
    have h : Match e sig b := p.matchRun hb
    obtain ⟨j, pos, bound, checked, quiet, uart, reads, stores, rsp, rip, frame, body, resume⟩ :=
      ref.nmiReturns w e sig b hb k (h.covered.mp cov) (h.checkedDelivery cov del)
    have start := cov.mono (Nat.le_succ k)
    have finish := h.covered.mpr checked
    refine ⟨j, pos, bound, finish, ?_⟩
    rw [h.state start, h.state cov, h.state finish, h.stepped start, h.obs cov]
    refine ⟨quiet, uart, reads, stores, rsp, rip, frame, ?_, resume⟩
    intro t after before
    rw [h.stepped (finish.mono (Nat.le_of_lt before)), h.obs (finish.mono before)]
    exact body t after before
  · intro w e sig b hb finite
    have h : Match e sig b := p.matchRun hb
    obtain ⟨⟨k, checked, user⟩, progress⟩ := ref.finiteNmiProgress w e sig b hb finite
    have cov := h.covered.mpr checked
    refine ⟨⟨k, cov, ?_⟩, ?_⟩
    · rw [h.state cov]
      exact user
    · intro all
      have eq : traceWith e sig b = Checked.Execution.traceWith e sig b :=
        funext fun n => h.state (all n)
      rw [eq]
      exact progress fun n => h.covered.mp (all n)

theorem Replays.memory (p : Replays) (ref : Checked.selectedMemoryConfinement)
    (writes : Ring3StepConfined Kernel.Proofs.selectedKernel awsInterruptProfile)
    (reads : Ring3ReadConfined Kernel.Proofs.selectedKernel) : selectedMemoryConfinement := by
  refine ⟨writes, reads, ?_, ⟨p.interruptSafety ref.safety.1, ?_⟩, ?_,
    p.interruptMasking ref.interruptsClear, ?_⟩
  · intro w e sig b hb k cov
    have h : Match e sig b := p.matchRun hb
    rw [h.state cov]
    exact ref.kernelImage w e sig b hb k (h.covered.mp cov)
  · intro w e b hb
    have h : Match e noSignals b := p.matchRun hb
    obtain ⟨k, checked, user⟩ := ref.safety.2 w e b hb
    have cov := h.covered.mpr checked
    refine ⟨k, cov, ?_⟩
    unfold traceState
    rw [h.state cov]
    exact user
  · intro w e b hb all
    have h : Match e noSignals b := p.matchRun hb
    have eq : traceState e b = Checked.Execution.traceState e b :=
      funext fun n => h.state (all n)
    rw [eq]
    exact ref.noHang w e b hb fun n => h.covered.mp (all n)
  · intro w e sig b hb id protectedFile k pa cov payload
    have h : Match e sig b := p.matchRun hb
    rw [h.state cov]
    exact ref.protectedFiles w e sig b hb id protectedFile k pa (h.covered.mp cov) payload

theorem Replays.egress (p : Replays) (ref : Checked.selectedEgressContainment)
    (auth : TransmitAuthority Kernel.Proofs.selectedKernel) : selectedEgressContainment := by
  refine ⟨?_, auth, ?_⟩
  · intro w e sig b hb k cov
    have h : Match e sig b := p.matchRun hb
    dsimp only
    rw [h.state (cov.mono (Nat.le_succ k)), h.obs cov]
    exact ref.networkEgress w e sig b hb k (h.covered.mp cov)
  · intro w e sig b hb k pa cov
    have h : Match e sig b := p.matchRun hb
    rw [h.state cov]
    exact ref.memoryFootprint w e sig b hb k pa (h.covered.mp cov)

end Kernel.Proofs.Refinement
