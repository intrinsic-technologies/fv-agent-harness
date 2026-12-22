import Harness.Proofs.ProcessTransportInitStage
import Harness.Proofs.ProcessTransportInitWrappers

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v w : Slot.CPU} {i j f ra len : Nat} {arg : Word}
    {r : KernelRun} {k m n t : Nat} {cfg : FilterConfig} {z : Socket}

theorem sslCall (p : Secure.Setup.State s 0x13d4) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : Linked r k n t cfg z s) :
    Progress r k n t cfg z s 0x13e0 := by
  obtain ⟨a,h⟩ := pointer p 0x13db 0x100160130 (op := op13d4 p.wide)
    (pinned13d4 p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x1ebaa 0x13e0 0x1d7ca
    (pinned13db p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13db q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13db q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact Caller.invoke p cut view forms (h.enter c edge cut view forms link) ssl .stream

theorem configCall (p : Secure.Setup.State s 0x13e0) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : Linked r k n t cfg z s) :
    Progress r k n t cfg z s 0x13ec := by
  obtain ⟨a,h⟩ := pointer p 0x13e7 0x1001602c0 (op := op13e0 p.wide)
    (pinned13e0 p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x1f26f 0x13ec 0x1de83
    (pinned13e7 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13e7 q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13e7 q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact Caller.invoke p cut view forms (h.enter c edge cut view forms link) config .config

theorem rootsCall (p : Secure.Setup.State s 0x13ec) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : Linked r k n t cfg z s) :
    Progress r k n t cfg z s 0x13f8 := by
  obtain ⟨a,h⟩ := pointer p 0x13f3 0x100160390 (op := op13ec p.wide)
    (pinned13ec p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x260f5 0x13f8 0x24cfd
    (pinned13f3 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13f3 q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13f3 q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact Caller.invoke p cut view forms (h.enter c edge cut view forms link) roots .roots

theorem sequence (p : Secure.Setup.State s 0x13d4) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : Linked r k n t cfg z s) :
    Progress r k n t cfg z s 0x13f8 := by
  apply (sslCall p cut view forms link).next
  intro m a first atConfig
  apply (configCall atConfig cut view forms first).next
  intro l b second atRoots
  exact rootsCall atRoots cut view forms second

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
