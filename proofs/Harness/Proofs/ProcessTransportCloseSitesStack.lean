import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ServiceElfOpsSecure

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem closebb4 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xbb4 := by
  intro j s u bytes h
  have pin : Slice image 0xbb4 [0x55] :=
    Ops.pinnedbb4 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) op.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebb8 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xbb8 := by
  intro j s u bytes h
  have pin : Slice image 0xbb8 [0x53] :=
    Ops.pinnedbb8 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x53 (by decide) op.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebb9 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xbb9 := by
  intro j s u bytes h
  have pin : Slice image 0xbb9 [0x50] :=
    Ops.pinnedbb9 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x50 (by decide) op.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec15 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xc15 := by
  intro j s u bytes h
  have pin : Slice image 0xc15 [0x5b] :=
    Ops.pinnedc15 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (stackPtr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5b (by decide) op.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec16 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xc16 := by
  intro j s u bytes h
  have pin : Slice image 0xc16 [0x5d] :=
    Ops.pinnedc16 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (stackPtr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) op.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebba (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xbba := by
  intro j s u bytes h
  have pin : Slice image 0xbba [0xe8, 0xa5, 0xf5, 0xff, 0xff] :=
    Ops.pinnedbba (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffff5a5
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl,op.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebd7 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xbd7 := by
  intro j s u bytes h
  have pin : Slice image 0xbd7 [0xe8, 0x88, 0xf5, 0xff, 0xff] :=
    Ops.pinnedbd7 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffff588
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl,op.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebe1 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xbe1 := by
  intro j s u bytes h
  have pin : Slice image 0xbe1 [0xe8, 0x77, 0xfb, 0xff, 0xff] :=
    Ops.pinnedbe1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffffb77
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl,op.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec0c (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xc0c := by
  intro j s u bytes h
  have pin : Slice image 0xc0c [0xe8, 0xe3, 0xf7, 0xff, 0xff] :=
    Ops.pinnedc0c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffff7e3
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl,op.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem close1873 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1873 := by
  intro j s u bytes h
  have pin : Slice image 0x1873 [0xe8, 0x2e, 0xf3, 0xff, 0xff] :=
    Ops.pinned1873 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s (pushAddr s) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0xfffff32e
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; decide) ⟨rfl,op.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
