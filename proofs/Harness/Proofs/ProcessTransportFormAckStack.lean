import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotStackSpec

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

theorem ackF0F (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xf0f := by
  intro j s u bytes h
  have pin : Slice image 0xf0f [0x55] :=
    Ops.pinnedf0f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF13 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xf13 := by
  intro j s u bytes h
  have pin : Slice image 0xf13 [0x41, 0x56] :=
    Ops.pinnedf13 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pushRex 0x41 0x56 (by decide) (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF15 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xf15 := by
  intro j s u bytes h
  have pin : Slice image 0xf15 [0x53] :=
    Ops.pinnedf15 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x53 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF72 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xf72 := by
  intro j s u bytes h
  have pin : Slice image 0xf72 [0x5B] :=
    Ops.pinnedf72 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5B (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF73 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xf73 := by
  intro j s u bytes h
  have pin : Slice image 0xf73 [0x41, 0x5E] :=
    Ops.pinnedf73 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.popRex 0x41 0x5E (by decide) (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF75 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xf75 := by
  intro j s u bytes h
  have pin : Slice image 0xf75 [0x5D] :=
    Ops.pinnedf75 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5D (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
