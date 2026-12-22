import Harness.Proofs.ProcessSlotFamily
import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.High
open Kernel.Spec.Platform Kernel.Spec.Execution
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Supports (f : FormFamily) (i : Nat) (bytes : List UInt8) : Prop :=
  ∀ (s : Slot.CPU) (phys : Bindings), s.RIP = pcAt i →
    (siteAccess i).Mapped s i bytes.length →
    ∃ flags, f JobChannel.Broker.Linked.Binary.Slot3.profile phys
      (knownAt (pcAt i)) s bytes flags ∧
      ∀ bit, (liveOut i).getLsbD bit = true → flags bit = true

variable {r : KernelRun} {k t i b : Nat} {bytes : List UInt8} {f : FormFamily}

theorem executes (p : Horizon r k t) (rule : SlotTransportFor f)
    (cert : Supports f i bytes) (pin : Slice image i bytes)
    (len : siteLength i = bytes.length := by rfl) : ExecutesSite r t i := by
  intro j s u actual h
  have eq := h.bytes pin len
  subst actual
  obtain ⟨flags,form,live⟩ := cert s
    (mkStepBindings r.env.staticBindings (steppedWith r.env r.signals r.initial j).tsc)
    h.ip h.operand
  rw [← h.ip] at form
  exact SiteOutput.ofAfter (rule JobChannel.Broker.Linked.Binary.Slot3.profile
    r.world r.env r.signals r.initial j 0 Slot.home Slot.pages r.boot
    s u bytes (knownAt s.RIP) flags (p.cov.mono h.lt) h.before.user h.user
    h.event h.irqMask h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    form h.code h.step h.after) live

theorem covered (p : Horizon r k t) (rule : SlotTransportFor f)
    (cert : Supports f i bytes) (pin : Slice image i bytes)
    (len : siteLength i = bytes.length)
    (gap : ∀ d : Fin (b - (i+1)), siteLength (i+1+d.val) = 0) :
    SiteRange r t i b :=
  SiteRange.one (executes p rule cert pin len) gap

end JobChannel.HTTPS.Agent.ServiceElf.Transport.High
