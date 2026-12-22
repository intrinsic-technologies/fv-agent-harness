import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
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

theorem site156a (p : Horizon r k t) (rule : JccRel32Step) : ExecutesSite r t 0x156a := by
  intro j s u bytes h
  have pin : Slice image 0x156a [0x0f, 0x85, 0x94, 0x00, 0x00, 0x00] :=
    Ops.pinned156a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x94 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site157e (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x157e := by
  intro j s u bytes h
  have pin : Slice image 0x157e [0xe8, 0xd0, 0xdb, 0x01, 0x00] :=
    Ops.pinned157e (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x1dbd0
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1585 (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x1585 := by
  intro j s u bytes h
  have pin : Slice image 0x1585 [0x75, 0x7d] :=
    Ops.pinned1585 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x7d reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1587 (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x1587 := by
  intro j s u bytes h
  have pin : Slice image 0x1587 [0xe8, 0xd8, 0xeb, 0xff, 0xff] :=
    Ops.pinned1587 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xffffebd8
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site158f (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x158f := by
  intro j s u bytes h
  have pin : Slice image 0x158f [0x74, 0x73] :=
    Ops.pinned158f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x73 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1598 (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x1598 := by
  intro j s u bytes h
  have pin : Slice image 0x1598 [0x73, 0x6a] :=
    Ops.pinned1598 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 3 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 0x6a reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15a1 (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x15a1 := by
  intro j s u bytes h
  have pin : Slice image 0x15a1 [0x73, 0x61] :=
    Ops.pinned15a1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 3 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 0x61 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15ad (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x15ad := by
  intro j s u bytes h
  have pin : Slice image 0x15ad [0x75, 0x55] :=
    Ops.pinned15ad (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x55 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15b6 (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x15b6 := by
  intro j s u bytes h
  have pin : Slice image 0x15b6 [0xe8, 0x9d, 0xda, 0x01, 0x00] :=
    Ops.pinned15b6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x1da9d
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15bd (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x15bd := by
  intro j s u bytes h
  have pin : Slice image 0x15bd [0x75, 0x45] :=
    Ops.pinned15bd (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x45 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15c6 (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x15c6 := by
  intro j s u bytes h
  have pin : Slice image 0x15c6 [0xe8, 0xd4, 0xda, 0x01, 0x00] :=
    Ops.pinned15c6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x1dad4
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15ce (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x15ce := by
  intro j s u bytes h
  have pin : Slice image 0x15ce [0x74, 0x34] :=
    Ops.pinned15ce (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x34 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15d7 (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x15d7 := by
  intro j s u bytes h
  have pin : Slice image 0x15d7 [0xe8, 0x6f, 0xda, 0x01, 0x00] :=
    Ops.pinned15d7 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x1da6f
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15df (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x15df := by
  intro j s u bytes h
  have pin : Slice image 0x15df [0x74, 0x23] :=
    Ops.pinned15df (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x23 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15eb (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x15eb := by
  intro j s u bytes h
  have pin : Slice image 0x15eb [0xe8, 0xf0, 0xea, 0xff, 0xff] :=
    Ops.pinned15eb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xffffeaf0
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl, operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15f2 (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x15f2 := by
  intro j s u bytes h
  have pin : Slice image 0x15f2 [0x75, 0x10] :=
    Ops.pinned15f2 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x10 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1600 (p : Horizon r k t) (rule : JmpRel8Step) : ExecutesSite r t 0x1600 := by
  intro j s u bytes h
  have pin : Slice image 0x1600 [0xeb, 0x02] :=
    Ops.pinned1600 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x2 (by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
