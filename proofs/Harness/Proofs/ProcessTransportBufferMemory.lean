import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessSlotReadAluSpec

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

theorem at190 (p : Horizon r k t) : ExecutesSite r t 0x190 := by
  intro j s u bytes h
  have pin : Slice image 0x190 [0x48, 0x8B, 0x47, 0x08] :=
    Ops.pinned190 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (pcAt 0x190 + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at194 (p : Horizon r k t) : ExecutesSite r t 0x194 := by
  intro j s u bytes h
  have pin : Slice image 0x194 [0x4C, 0x8B, 0x47, 0x10] :=
    Ops.pinned194 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 7 (.d8 0x10)).addr s (pcAt 0x194 + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x4c (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1b3 (stores : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x1b3 := by
  intro j s u bytes h
  have pin : Slice image 0x1b3 [0xC7, 0x47, 0x18, 0x01, 0x00, 0x00, 0x00] :=
    Ops.pinned1b3 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 7 (.d8 0x18)).addr s (pcAt 0x1b3 + 7)) 4 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m32_imm32 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1c6 (addMem : ReadAlu.AddR64M64) (p : Horizon r k t) : ExecutesSite r t 0x1c6 := by
  intro j s u bytes h
  have pin : Slice image 0x1c6 [0x48, 0x03, 0x07] :=
    Ops.pinned1c6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 7 .none).addr s (pcAt 0x1c6 + 3)) 8 := h.operand
  have out := addMem (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1cb (loads : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x1cb := by
  intro j s u bytes h
  have pin : Slice image 0x1cb [0x44, 0x8A, 0x04, 0x0E] :=
    Ops.pinned1cb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 6 (some 1) 0 .none).addr s (pcAt 0x1cb + 4)) 1 := h.operand
  have out := loads (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r8Rex 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1cf (stores : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x1cf := by
  intro j s u bytes h
  have pin : Slice image 0x1cf [0x44, 0x88, 0x04, 0x08] :=
    Ops.pinned1cf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 0 (some 1) 0 .none).addr s (pcAt 0x1cf + 4)) 1 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_r8_rex 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1db (p : Horizon r k t) : ExecutesSite r t 0x1db := by
  intro j s u bytes h
  have pin : Slice image 0x1db [0x48, 0x8B, 0x47, 0x08] :=
    Ops.pinned1db (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (pcAt 0x1db + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1e3 (store64 : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0x1e3 := by
  intro j s u bytes h
  have pin : Slice image 0x1e3 [0x48, 0x89, 0x47, 0x08] :=
    Ops.pinned1e3 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (pcAt 0x1e3 + 4)) 8 := h.operand
  have out := store64 (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1f3 (cmpMem : ReadAlu.CmpM8Imm8) (p : Horizon r k t) : ExecutesSite r t 0x1f3 := by
  intro j s u bytes h
  have pin : Slice image 0x1f3 [0x80, 0x7C, 0x16, 0x01, 0x00] :=
    Ops.pinned1f3 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 6 (some 2) 0 (.d8 0x1)).addr s (pcAt 0x1f3 + 5)) 1 := h.operand
  have out := cmpMem (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.sib 6 (some 2) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  have flags := FlagSet.zf
    (known := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt s.RIP)
      (cmpM8Imm8Effect s.RIP 5 (.sib 6 (some 2) 0 (.d8 1)) 0 s)) rfl
  exact SiteOutput.ofAfter out (flags.project (i := 0x1f3) (by decide))

theorem at246 (stores : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x246 := by
  intro j s u bytes h
  have pin : Slice image 0x246 [0x44, 0x88, 0x5E, 0xFF] :=
    Ops.pinned246 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 6 (.d8 0xff)).addr s (pcAt 0x246 + 4)) 1 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_r8_rex 0x44 (by decide) 3 (.base 6 (.d8 0xff)) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
