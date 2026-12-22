import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStoreForms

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

theorem closeba6 (run : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xba6 := by
  intro j s u bytes h
  have pin : Slice image 0xba6 [0x8b, 0x05, 0x18, 0xe7, 0x02, 0x00] :=
    Ops.pinnedba6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e718).addr s (pcAt 0xba6 + 6)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low 0 (.rip 0x2e718) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebc9 (run : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xbc9 := by
  intro j s u bytes h
  have pin : Slice image 0xbc9 [0x8b, 0x05, 0xf1, 0xe6, 0x02, 0x00] :=
    Ops.pinnedbc9 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e6f1).addr s (pcAt 0xbc9 + 6)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low 0 (.rip 0x2e6f1) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebcf (run : ReadAlu.CmpR32M32) (p : Horizon r k t) : ExecutesSite r t 0xbcf := by
  intro j s u bytes h
  have pin : Slice image 0xbcf [0x3b, 0x05, 0xe7, 0xe6, 0x02, 0x00] :=
    Ops.pinnedbcf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e6e7).addr s (pcAt 0xbcf + 6)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0 (.rip 0x2e6e7) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf (by rfl)).project (by decide))

theorem closebea (run : ReadAlu.CmpM32Imm8) (p : Horizon r k t) : ExecutesSite r t 0xbea := by
  intro j s u bytes h
  have pin : Slice image 0xbea [0x83, 0x3d, 0xd3, 0xe6, 0x02, 0x00, 0x04] :=
    Ops.pinnedbea (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e6d3).addr s (pcAt 0xbea + 7)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x2e6d3) (by decide) (by decide) (by decide) 0x4
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf (by rfl)).project (by decide))

theorem closebf3 (run : ReadAlu.CmpM64Imm8) (p : Horizon r k t) : ExecutesSite r t 0xbf3 := by
  intro j s u bytes h
  have pin : Slice image 0xbf3 [0x48, 0x83, 0x3d, 0xa5, 0xe6, 0x02, 0x00, 0x00] :=
    Ops.pinnedbf3 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e6a5).addr s (pcAt 0xbf3 + 8)) 8 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) (.rip 0x2e6a5) (by decide) (by decide) (by decide) 0x0
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf (by rfl)).project (by decide))

theorem closebfd (run : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xbfd := by
  intro j s u bytes h
  have pin : Slice image 0xbfd [0x8b, 0x3d, 0xb9, 0xe6, 0x02, 0x00] :=
    Ops.pinnedbfd (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e6b9).addr s (pcAt 0xbfd + 6)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.r32Low 7 (.rip 0x2e6b9) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec17 (run : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xc17 := by
  intro j s u bytes h
  have pin : Slice image 0xc17 [0xc7, 0x05, 0xa3, 0xe6, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00] :=
    Ops.pinnedc17 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have op : OperandBytes s ((AddrMode.rip 0x2e6a3).addr s (pcAt 0xc17 + 10)) 4 :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m32_imm32 (.rip 0x2e6a3) (by decide) (by decide) (by decide) 0x0)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact op.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
