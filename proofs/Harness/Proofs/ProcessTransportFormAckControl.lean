import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem ackF01 (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xf01 := by
  intro j s u bytes h
  have pin : Slice image 0xf01 [0x74, 0x73] :=
    Ops.pinnedf01 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x73 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF0D (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xf0d := by
  intro j s u bytes h
  have pin : Slice image 0xf0d [0x77, 0x67] :=
    Ops.pinnedf0d (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 7 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    7 0x67 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF5D (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xf5d := by
  intro j s u bytes h
  have pin : Slice image 0xf5d [0x74, 0x13] :=
    Ops.pinnedf5d (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x13 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF30 (call : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xf30 := by
  intro j s u bytes h
  have pin : Slice image 0xf30 [0xE8, 0x0A, 0xF1, 0xFF, 0xFF] :=
    Ops.pinnedf30 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := call (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffff10a
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF5F (call : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xf5f := by
  intro j s u bytes h
  have pin : Slice image 0xf5f [0xE8, 0x00, 0xF2, 0xFF, 0xFF] :=
    Ops.pinnedf5f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := call (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffff200
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
