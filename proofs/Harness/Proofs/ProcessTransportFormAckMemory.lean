import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotWriteAluSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStoreForms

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

theorem ackEF7 (loads : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xef7 := by
  intro j s u bytes h
  have pin : Slice image 0xef7 [0x8B, 0x0D, 0xC3, 0xE3, 0x02, 0x00] :=
    Ops.pinnedef7 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e3c3).addr s (pcAt 0xef7 + 6)) 4 := h.operand
  have out := loads (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low 1 (.rip 0x2e3c3) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF03 (loads : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xf03 := by
  intro j s u bytes h
  have pin : Slice image 0xf03 [0x8B, 0x15, 0xB3, 0xE3, 0x02, 0x00] :=
    Ops.pinnedf03 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e3b3).addr s (pcAt 0xf03 + 6)) 4 := h.operand
  have out := loads (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low 2 (.rip 0x2e3b3) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF35 (update : WriteAluStep) (p : Horizon r k t) : ExecutesSite r t 0xf35 := by
  intro j s u bytes h
  have pin : Slice image 0xf35 [0x4C, 0x29, 0x35, 0x64, 0xE3, 0x02, 0x00] :=
    Ops.pinnedf35 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e364).addr s (pcAt 0xf35 + 7)) 8 := h.operand
  have out := update (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.sub 6) 0x4c (by decide) (.rip 0x2e364) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2,
      by rw [h.ip]; exact operand.perms.2.mem⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF3C (stores : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xf3c := by
  intro j s u bytes h
  have pin : Slice image 0xf3c [0x89, 0x1D, 0x7E, 0xE3, 0x02, 0x00] :=
    Ops.pinnedf3c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e37e).addr s (pcAt 0xf3c + 6)) 4 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m32_r32_low 3 (.rip 0x2e37e) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF42 (stores : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xf42 := by
  intro j s u bytes h
  have pin : Slice image 0xf42 [0xC7, 0x05, 0x7C, 0xE3, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00] :=
    Ops.pinnedf42 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e37c).addr s (pcAt 0xf42 + 10)) 4 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m32_imm32 (.rip 0x2e37c) (by decide) (by decide) (by decide) 0x0)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF4C (stores : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xf4c := by
  intro j s u bytes h
  have pin : Slice image 0xf4c [0x48, 0xC7, 0x05, 0x79, 0xE3, 0x02, 0x00, 0x00, 0xC2, 0xEB, 0x0B] :=
    Ops.pinnedf4c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e379).addr s (pcAt 0xf4c + 11)) 8 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m64_imm32 0x48 (by decide) (.rip 0x2e379) (by decide) (by decide) (by decide) 0xbebc200)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF57 (cmp : ReadAlu.CmpM32R32) (p : Horizon r k t) : ExecutesSite r t 0xf57 := by
  intro j s u bytes h
  have pin : Slice image 0xf57 [0x39, 0x1D, 0x5F, 0xE3, 0x02, 0x00] :=
    Ops.pinnedf57 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e35f).addr s (pcAt 0xf57 + 6)) 4 := h.operand
  have out := cmp (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 (.rip 0x2e35f) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf rfl).project (by decide))

theorem ackF64 (add : ReadAlu.AddR64M64) (p : Horizon r k t) : ExecutesSite r t 0xf64 := by
  intro j s u bytes h
  have pin : Slice image 0xf64 [0x48, 0x03, 0x05, 0x65, 0xE3, 0x02, 0x00] :=
    Ops.pinnedf64 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e365).addr s (pcAt 0xf64 + 7)) 8 := h.operand
  have out := add (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x2e365) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem ackF6B (mov : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0xf6b := by
  intro j s u bytes h
  have pin : Slice image 0xf6b [0x48, 0x89, 0x05, 0x9E, 0xF1, 0x05, 0x00] :=
    Ops.pinnedf6b (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5f19e).addr s (pcAt 0xf6b + 7)) 8 := h.operand
  have out := mov (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5f19e) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
