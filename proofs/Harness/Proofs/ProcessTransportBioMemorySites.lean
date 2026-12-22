import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotWriteAluSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

theorem sitec22 (p : Horizon r k t) (step : LoadForms) : ExecutesSite r t 0xc22 := by
  intro j s u bytes h
  have pin : Slice image 0xc22 [0x8B, 0x0D, 0x9C, 0xE6, 0x02, 0x00] :=
    Ops.pinnedc22 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e69c).addr s (pcAt 0xc22 + 6)) 4 :=
    h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low 1 (.rip 0x2e69c) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem sitec93 (p : Horizon r k t) (step : WriteAluStep) : ExecutesSite r t 0xc93 := by
  intro j s u bytes h
  have pin : Slice image 0xc93 [0x4C, 0x01, 0x25, 0x06, 0xE6, 0x02, 0x00] :=
    Ops.pinnedc93 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e606).addr s (pcAt 0xc93 + 7)) 8 :=
    h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.add 4) 0x4c (by decide) (.rip 0x2e606) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2,
      by rw [h.ip]; exact operand.perms.2.mem⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
