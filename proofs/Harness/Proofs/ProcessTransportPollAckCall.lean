import Harness.Proofs.ProcessTransportPollAck
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s : X86.State σ} {n : Nat} {vs : List Word}
    {z : Socket} {cfg : FilterConfig}

structure AfterAck (s : X86.State σ) (n : Nat) (vs : List Word) (cfg : FilterConfig)
    (z : Socket) (t : X86.State σ) : Prop where
  frame : Fr t 0x9e9 n vs
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  writes : AckWrites s t (stackPtr s).toNat ((stackPtr s).toNat-80)
  access : GlobalAccess t
  socket : SocketAt t z
  reach : Reach cfg z

theorem pollAckCall [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (p : Fr s 0x9e4 (n+10) vs) (a : GlobalAccess s)
    (socket : SocketAt s z) (online : z.phase = .online) (reach : Reach cfg z)
    (ack : UInt32) (arg : dword s 7 = ack.toBitVec) :
    AckRoute env s (AfterAck s (n+10) vs cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z (.poll (.accepted ack)))) := by
  have entry : At s 0x9e4 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨b,call⟩ := entry.call p.bank.room 0xef7 0x9e9 0x50e
    (pinned9e4 p.wide) rfl rfl (by decide)
  obtain ⟨fb,desc,spill⟩ := Clock.pushedFrame p call
  have depth : (stackPtr b).toNat + 8 = (stackPtr s).toNat := desc.rsp
  have stack := saved_change p.bank call.mem
  have writes : AckWrites s b (stackPtr s).toNat ((stackPtr s).toNat-80) :=
    AckWrites.stack spill (by have := fb.bank.free.low; omega) (Nat.le_refl _)
      p.bank.free.low (by omega)
  have valid := reach.tracked.valid
  have qb := ackStack (socket.queue online) valid.1 stack
  have argB : dword b 7 = ack.toBitVec := by
    unfold dword
    rw [call.keep 7 (by decide)]
    exact arg
  have route := onAckRoute env ack fb (a.keep stack) qb valid.1 valid.2.1 argB
  have cert := CertStep.ofStep entry (op9e4 p.wide) ⟨entry.ip,p.bank.room⟩ (pinned9e4 p.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  apply AckRoute.prepend (.one cert)
  apply route.bind
  intro t ht
  have all := writes.join (ht.writes.grow (by omega) (by omega))
  have sp : stackPtr t = stackPtr s := by
    rw [ht.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  exact ⟨t,.nil t,⟨ht.frame.mapped,p.wide,ht.frame.ready,ht.frame.rip,
    p.bank.next sp all.change (Nat.le_refl _)⟩,sp,thenKept (singleKept call.keep) ht.saved,
    all,a.keep all.change,all.socket socket online ack ht.queue,
    .next (.poll (.accepted ack)) reach online⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
