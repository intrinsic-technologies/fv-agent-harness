import Kernel.Proofs.World
import Kernel.Proofs.Checked.Ingress
import Kernel.Proofs.Checked.Memory
import Kernel.Proofs.Checked.Transport

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.PinnedKernel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {a : KernelArtifact} {profile : InterruptProfile}

theorem quiet_progress (p : Kernel.Proofs.Checked.FiniteNmiProgress a) (s : Kernel.Proofs.Checked.InterruptSafety a) :
    Kernel.Proofs.Checked.KernelSafety a ∧ Kernel.Proofs.Checked.NoKernelHang a := by
  have quiet : ∃ N : Nat, ∀ k ≥ N, noSignals k ≠ some .nmi :=
    ⟨0, fun _ _ => by simp [noSignals]⟩
  exact ⟨⟨s, fun w e b hb => (p w e noSignals b hb quiet).1⟩,
    fun w e b hb => (p w e noSignals b hb quiet).2⟩

theorem ingress_outputs (p : Kernel.Proofs.Checked.IngressIsolation a profile) :
    Kernel.Proofs.Checked.IngressNoninterference a (fun w => allowedIngressFrame (effectiveCfg a w.deviceMac)) := by
  intro w e sig rx n b boot hr hc
  obtain ⟨hm, states⟩ := p w e sig rx n b boot hr hc
  refine ⟨hm, fun k hk => ?_⟩
  exact (states k (Nat.le_of_lt hk)).2.2.2.2.2.2.2.2.2 hk

theorem transport_authority (p : ∀ sig, Kernel.Proofs.Checked.NetworkTransportIsolation a sig) :
    Kernel.Proofs.Checked.TransmitAuthority a := by
  intro w e sig b hb k hc
  have step := ((p sig).2 w e b hb).2.2 k (hc.mono (Nat.le_succ k))
  exact (step.2.2.2.2.2.2.2 hc).2.2.1

variable [Kernel.Proofs.NetworkConfig]

theorem stack_of_return (p : Kernel.Proofs.Checked.NmiReturns pin awsInterruptProfile) :
    Kernel.Proofs.Checked.NmiOnOwnStack pin awsInterruptProfile := by
  intro w e sig b hb k hc deliver
  obtain ⟨j, _, _, _, _, _, _, _, rsp, _⟩ := p w e sig b hb k hc deliver
  unfold Kernel.Proofs.Checked.NmiOnStackAt
  rw [rsp]
  decide

end Kernel.Proofs.Direct
