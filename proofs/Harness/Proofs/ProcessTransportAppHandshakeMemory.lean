import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStoreForms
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

theorem site1570 (p : Horizon r k t) (rule : StoreSteps) : ExecutesSite r t 0x1570 := by
  intro j s u bytes h
  have pin : Slice image 0x1570 [0xc6, 0x05, 0x01, 0xf1, 0x15, 0x00, 0x01] :=
    Ops.pinned1570 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x15f101).addr s (pcAt 0x1570 + 7)) 1 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_imm8 (.rip 0x15f101) (by decide) (by decide) (by decide) 0x1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1591 (p : Horizon r k t) (rule : ReadAlu.CmpR64M64) : ExecutesSite r t 0x1591 := by
  intro j s u bytes h
  have pin : Slice image 0x1591 [0x48, 0x3b, 0x05, 0x80, 0xeb, 0x05, 0x00] :=
    Ops.pinned1591 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5eb80).addr s (pcAt 0x1591 + 7)) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5eb80) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  refine SiteOutput.ofAfter out ?_
  refine FlagSet.project (m := 65) ?_ (by decide)
  exact FlagSet.cfZf rfl rfl

theorem site159a (p : Horizon r k t) (rule : ReadAlu.CmpR64M64) : ExecutesSite r t 0x159a := by
  intro j s u bytes h
  have pin : Slice image 0x159a [0x48, 0x3b, 0x05, 0x7f, 0xeb, 0x05, 0x00] :=
    Ops.pinned159a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5eb7f).addr s (pcAt 0x159a + 7)) 8 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5eb7f) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  refine SiteOutput.ofAfter out ?_
  refine FlagSet.project (m := 65) ?_ (by decide)
  exact FlagSet.cfZf rfl rfl

theorem site15a3 (p : Horizon r k t) (rule : ReadAlu.CmpM32Imm32) : ExecutesSite r t 0x15a3 := by
  intro j s u bytes h
  have pin : Slice image 0x15a3 [0x81, 0x3d, 0x8f, 0xeb, 0x15, 0x00, 0x04, 0x03, 0x00, 0x00] :=
    Ops.pinned15a3 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x15eb8f).addr s (pcAt 0x15a3 + 10)) 4 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x15eb8f) (by decide) (by decide) (by decide) 0x304
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  refine SiteOutput.ofAfter out ?_
  refine FlagSet.project (m := 65) ?_ (by decide)
  exact FlagSet.cfZf rfl rfl

theorem site15f4 (p : Horizon r k t) (rule : StoreSteps) : ExecutesSite r t 0x15f4 := by
  intro j s u bytes h
  have pin : Slice image 0x15f4 [0xc6, 0x05, 0x2d, 0xeb, 0x05, 0x00, 0x01] :=
    Ops.pinned15f4 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5eb2d).addr s (pcAt 0x15f4 + 7)) 1 := h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_imm8 (.rip 0x5eb2d) (by decide) (by decide) (by decide) 0x1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
