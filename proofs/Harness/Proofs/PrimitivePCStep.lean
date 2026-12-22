import Harness.Proofs.PrimitivePCSpec
import Harness.Proofs.ProcessSlotFamily
import Harness.Proofs.ProcessTransportFormFlags

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Primitive
open Kernel.Spec.Platform Kernel.Spec.Execution
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

theorem site (p : Horizon r k t)
    {form : FormFamily} (transport : SlotTransportFor form)
    (raw : List UInt8) (pin : Slice image i raw)
    (cert : ∀ (j : Nat) (s : Slot.CPU), s.RIP = pcAt i →
      (siteAccess i).Mapped s i raw.length →
      form (home := Slot.home) (live := Slot.pages)
        JobChannel.Broker.Linked.Binary.Slot3.profile
        (mkStepBindings r.env.staticBindings (steppedWith r.env r.signals r.initial j).tsc)
        (knownAt (pcAt i)) s raw (liveOut i).getLsbD)
    (len : siteLength i = raw.length := by rfl) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have before := h.before.agree
  rw [h.ip] at before
  exact transport JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u raw (knownAt (pcAt i)) (liveOut i).getLsbD
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear
    h.before.root h.before.mapped h.ready before (cert j s h.ip h.operand) h.code h.step h.after

theorem dead {mask : BitVec 64} {known : Nat → Bool} (empty : mask = 0) :
    ∀ bit, mask.getLsbD bit = true → known bit = true := by
  subst mask
  exact FlagSet.empty known

theorem zeroFlag {mask : BitVec 64} {known : Nat → Bool} (zf : known 6 = true) (onlyZero : mask = 64) :
    ∀ bit, mask.getLsbD bit = true → known bit = true := by
  subst mask
  exact FlagSet.zf zf

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Primitive
