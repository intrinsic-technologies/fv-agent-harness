import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem at1b1 (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1b1 := by
  intro j s u bytes h
  have pin : Slice image 0x1b1 [0x73, 0x0A] :=
    Ops.pinned1b1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 3 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 0x0A reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1c0 (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1c0 := by
  intro j s u bytes h
  have pin : Slice image 0x1c0 [0x74, 0x1E] :=
    Ops.pinned1c0 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x1E reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1c2 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1c2 := by
  intro j s u bytes h
  have pin : Slice image 0x1c2 [0x55] :=
    Ops.pinned1c2 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1d9 (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1d9 := by
  intro j s u bytes h
  have pin : Slice image 0x1d9 [0x75, 0xF0] :=
    Ops.pinned1d9 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0xF0 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1df (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1df := by
  intro j s u bytes h
  have pin : Slice image 0x1df [0x5D] :=
    Ops.pinned1df (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1e7 (ret : RetStep) (p : Horizon r k t) : ExecutesSite r t 0x1e7 := by
  intro j s u bytes h
  have pin : Slice image 0x1e7 [0xC3] :=
    Ops.pinned1e7 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := h.operand
  have out := ret (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1e8 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1e8 := by
  intro j s u bytes h
  have pin : Slice image 0x1e8 [0x55] :=
    Ops.pinned1e8 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1fc (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1fc := by
  intro j s u bytes h
  have pin : Slice image 0x1fc [0x75, 0xF5] :=
    Ops.pinned1fc (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0xF5 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1fe (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1fe := by
  intro j s u bytes h
  have pin : Slice image 0x1fe [0x5D] :=
    Ops.pinned1fe (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1ff (tailJump : JmpRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x1ff := by
  intro j s u bytes h
  have pin : Slice image 0x1ff [0xE9, 0x8C, 0xFF, 0xFF, 0xFF] :=
    Ops.pinned1ff (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := tailJump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xffffff8c (by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at204 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x204 := by
  intro j s u bytes h
  have pin : Slice image 0x204 [0x55] :=
    Ops.pinned204 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at254 (jump : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x254 := by
  intro j s u bytes h
  have pin : Slice image 0x254 [0x77, 0xD3] :=
    Ops.pinned254 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 7 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    7 0xD3 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at25d (call : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x25d := by
  intro j s u bytes h
  have pin : Slice image 0x25d [0xE8, 0x2E, 0xFF, 0xFF, 0xFF] :=
    Ops.pinned25d (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := call (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xffffff2e
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at266 (stack : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x266 := by
  intro j s u bytes h
  have pin : Slice image 0x266 [0x5D] :=
    Ops.pinned266 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at267 (ret : RetStep) (p : Horizon r k t) : ExecutesSite r t 0x267 := by
  intro j s u bytes h
  have pin : Slice image 0x267 [0xC3] :=
    Ops.pinned267 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := h.operand
  have out := ret (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
