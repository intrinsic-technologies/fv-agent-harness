import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ProcessSlotForms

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

variable {r : KernelRun} {k t i : Nat}

theorem noLiveOut (empty : liveOut i = 0) (known : Nat → Bool) :
    ∀ bit, (liveOut i).getLsbD bit = true → known bit = true := by
  intro bit live
  rw [empty] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem serviceSlotBase (v : Nat) (_ : Window.IsMapped Slot.pages v) :
    Window.base Slot.home v = slotByte 0 v := by
  unfold Window.base RingThree.word slotByte
  rw [BitVec.ofNat_add]
  rfl

theorem ackF10 (p : Horizon r k t) : ExecutesSite r t 0xf10 := by
  intro j s u bytes h
  have pin : Slice image 0xf10 [0x48,0x89,0xe5] :=
    Ops.pinnedf10 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 0xe5 (by decide) (by decide) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem ackF26 (p : Horizon r k t) : ExecutesSite r t 0xf26 := by
  intro j s u bytes h
  have pin : Slice image 0xf26 [0x48,0x8b,0x15,0x73,0xe3,0x02,0] :=
    Ops.pinnedf26 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e373).addr s (pcAt 0xf26 + 7)) 8 :=
    h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x48 (by decide) 2 (.rip 0x2e373) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
