import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessTransportPollClockCert

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ]
    {s t u : X86.State σ} {i j n : Nat} {vs : List Word}

variable [StackModel σ] [Separate σ]

theorem startConnectClock (p : Fr s 0x352 (n+6) vs) :
    ∃ t a, CertClockCall s t a 0x357 := by
  have h : At s 0x352 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0x357 0xfffffe0d (pinned352 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (op352 p.wide) ⟨h.ip,p.bank.room⟩
    (pinned352 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall p call cert⟩

theorem readConnectClock (p : Fr s 0x36c (n+6) vs) :
    ∃ t a, CertClockCall s t a 0x371 := by
  have h : At s 0x36c := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0x371 0xfffffdf3 (pinned36c p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (op36c p.wide) ⟨h.ip,p.bank.room⟩
    (pinned36c p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall p call cert⟩

theorem startCloseClock (p : Fr s 0xbba (n+6) vs) :
    ∃ t a, CertClockCall s t a 0xbbf := by
  have h : At s 0xbba := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xbbf 0xfffff5a5 (pinnedbba p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (opbba p.wide) ⟨h.ip,p.bank.room⟩
    (pinnedbba p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall p call cert⟩

theorem readCloseClock (p : Fr s 0xbd7 (n+6) vs) :
    ∃ t a, CertClockCall s t a 0xbdc := by
  have h : At s 0xbd7 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xbdc 0xfffff588 (pinnedbd7 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep h (opbd7 p.wide) ⟨h.ip,p.bank.room⟩
    (pinnedbd7 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,certClockCall p call cert⟩

structure EnterPoll (s t : X86.State σ) (ret n : Nat) (vs : List Word) : Prop where
  call : Pushed s t 0x75d (pcAt ret)
  cert : CertStep s t
  frame : Fr t 0x75d (n+35) (pcAt ret :: vs)
  push : Descent s t 1
  spill : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem connectPoll (p : Fr s 0x3ac (n+36) vs) :
    ∃ t, EnterPoll s t 0x3b1 n vs := by
  have h : At s 0x3ac := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x75d 0x3b1 0x3ac (pinned3ac p.wide) rfl rfl (by decide)
  obtain ⟨q,d,ch⟩ := Clock.pushedFrame (n := n+35) p call
  have cert := CertStep.ofStep h (op3ac p.wide) ⟨h.ip,p.bank.room⟩
    (pinned3ac p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,call,cert,q,d,ch⟩

theorem closePoll (p : Fr s 0xbe1 (n+36) vs) :
    ∃ t, EnterPoll s t 0xbe6 n vs := by
  have h : At s 0xbe1 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x75d 0xbe6 0xfffffb77 (pinnedbe1 p.wide) rfl rfl (by decide)
  obtain ⟨q,d,ch⟩ := Clock.pushedFrame (n := n+35) p call
  have cert := CertStep.ofStep h (opbe1 p.wide) ⟨h.ip,p.bank.room⟩
    (pinnedbe1 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact ⟨t,call,cert,q,d,ch⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
