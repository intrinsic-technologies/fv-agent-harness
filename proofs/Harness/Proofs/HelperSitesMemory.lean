import Harness.Proofs.HelperSites
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotMulForm
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ServiceElfOpsUlib

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HelperSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem loadByte (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0x52 := by
  intro j s u bytes h
  have pin : Slice image 0x52 [0x40, 0x8a, 0x3c, 0x0e] :=
    Ops.pinned52 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 6 (some 1) 0 .none).addr s (pcAt 0x52 + 4)) 1 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r8Rex 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none)
      (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem storeByte (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x56 := by
  intro j s u bytes h
  have pin : Slice image 0x56 [0x40, 0x88, 0x3c, 0x08] :=
    Ops.pinned56 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 0 (some 1) 0 .none).addr s (pcAt 0x56 + 4)) 1 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_r8_rex 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none)
      (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem seconds (p : Horizon r k t) (run : ImulLoadImmStep) : ExecutesSite r t 0x17a := by
  intro j s u bytes h
  have pin : Slice image 0x17a [0x48, 0x69, 0x45, 0xf0, 0x00, 0xca, 0x9a, 0x3b] :=
    Ops.pinned17a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xf0)).addr s (pcAt 0x17a + 8)) 8 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.base 5 (.d8 0xf0))
      (by decide) (by decide) (by decide) 0x3b9aca00
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem nanoseconds (p : Horizon r k t) (run : ReadAlu.AddR64M64) : ExecutesSite r t 0x182 := by
  intro j s u bytes h
  have pin : Slice image 0x182 [0x48, 0x03, 0x45, 0xf8] :=
    Ops.pinned182 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xf8)).addr s (pcAt 0x182 + 4)) 8 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.base 5 (.d8 0xf8))
      (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HelperSites
