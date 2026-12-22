import Harness.Proofs.ProcessTransportBioReturn

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t u : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used n k cut i j retPc : Nat} {vs : List Word} {ptr : Word}

structure Called (s t : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used k j retPc : Nat) : Prop where
  state : Sending t cfg z peer cut ptr bs rest used
  frame : Fr t j k [pcAt retPc]
  call : Pushed s t j (pcAt retPc)
  cert : CertStep s t
  depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  below : (stackPtr s).toNat ≤ cut
  spill : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem Work.room (p : Work root s i (k+1) vs) : DataWritable s (pushAddr s) 8 := by
  obtain ⟨_,_,f⟩ := p.slots
  exact f.bank.room

theorem Work.called [Separate σ] (p : Work root s i (k+1) vs)
    (h : Sending s cfg z peer cut ptr bs rest used)
    (below : (stackPtr root).toNat ≤ cut)
    (step : Pushed s t j (pcAt retPc)) (cert : CertStep s t) :
    Called s t cfg z peer cut ptr bs rest used k j retPc := by
  obtain ⟨_,_,f⟩ := p.slots
  obtain ⟨q,d,ch⟩ := Clock.pushedFrame f step
  have depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat := d.rsp
  have hi := p.depth
  have low := q.bank.free.low
  exact ⟨h.scratch ch (by omega) (by omega),
    ⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free,q.bank.used.1,q.bank.used.2.1,trivial⟩,
    step,cert,depth,by omega,ch⟩

theorem Called.fewer (h : Called s t cfg z peer cut ptr bs rest used k j retPc)
    {r : Nat} (le : r ≤ k) : Fr t j r [pcAt retPc] :=
  ⟨h.frame.mapped,h.frame.wide,h.frame.ready,h.frame.rip,
    h.frame.bank.free.fewer le,h.frame.bank.used⟩

variable [StackModel σ] [Separate σ]

theorem BeforePush.call (h : BeforePush root s cfg z peer cut ptr bs rest used n (k+36) vs) :
    ∃ t, Called s t cfg z peer cut ptr bs rest (used+n) (k+35) 0xceb 0xc9f := by
  have p := h.work.here
  obtain ⟨t,step⟩ := p.call h.work.room 0xceb 0xc9f 0x4c (pinnedc9a p.wide) rfl rfl (by decide)
  exact ⟨t,h.work.called h.state h.below step
    (.ofStep p (opc9a p.wide) ⟨p.ip,h.work.room⟩ (pinnedc9a p.wide) (by decide)
      (by rw [step.rip]; decide) step.step)⟩

theorem Checking.call (h : Checking root s cfg z peer cut ptr bs rest used (k+36) vs 0xcb6) :
    ∃ t, Called s t cfg z peer cut ptr bs rest used (k+35) 0x75d 0xcbb := by
  have p := h.work.here
  obtain ⟨t,step⟩ := p.call h.work.room 0x75d 0xcbb 0xfffffaa2 (pinnedcb6 p.wide) rfl rfl (by decide)
  exact ⟨t,h.work.called h.state h.below step
    (.ofStep p (opcb6 p.wide) ⟨p.ip,h.work.room⟩ (pinnedcb6 p.wide) (by decide)
      (by rw [step.rip]; decide) step.step)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
