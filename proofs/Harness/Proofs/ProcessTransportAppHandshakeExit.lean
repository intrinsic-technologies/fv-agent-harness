import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsSecure

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem site160a (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x160a := by
  intro j s u bytes h
  have pin : Slice image 0x160a [0x5b] :=
    Ops.pinned160a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5b (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site160b (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x160b := by
  intro j s u bytes h
  have pin : Slice image 0x160b [0x41, 0x5c] :=
    Ops.pinned160b (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.popRex 0x41 0x5c (by decide) (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site160d (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x160d := by
  intro j s u bytes h
  have pin : Slice image 0x160d [0x41, 0x5d] :=
    Ops.pinned160d (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.popRex 0x41 0x5d (by decide) (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site160f (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x160f := by
  intro j s u bytes h
  have pin : Slice image 0x160f [0x41, 0x5e] :=
    Ops.pinned160f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.popRex 0x41 0x5e (by decide) (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1611 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1611 := by
  intro j s u bytes h
  have pin : Slice image 0x1611 [0x41, 0x5f] :=
    Ops.pinned1611 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.popRex 0x41 0x5f (by decide) (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1613 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1613 := by
  intro j s u bytes h
  have pin : Slice image 0x1613 [0x5d] :=
    Ops.pinned1613 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1614 (p : Horizon r k t) (rule : RetStep) : ExecutesSite r t 0x1614 := by
  intro j s u bytes h
  have pin : Slice image 0x1614 [0xc3] :=
    Ops.pinned1614 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
