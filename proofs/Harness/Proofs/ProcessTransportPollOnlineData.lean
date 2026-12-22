import Harness.Proofs.ProcessTransportPollDispatch
import Harness.Proofs.ProcessTransportPollLinkedAck
import Harness.Proofs.ProcessTransportPollData

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i n count : Nat} {vs : List Word}

theorem Round.afterData (h : Round root s cfg z₀ z 0x9f4 n count vs)
    (path : DataPath s t z i) : Round root t cfg z₀ z i n count vs := by
  obtain ⟨p,params⟩ := path.peer
  exact ⟨⟨⟨h.access.keep path.delta,h.route.keep path.delta (by decide),h.reach,path.socket,
      h.phase,params.size,fun _ => ⟨p,params⟩⟩,
    h.here.net path.toAt path.sp path.kept path.delta,h.writes.join (.net path.delta h.high),
    h.same,h.online,fun old => path.dead (h.dead old)⟩,h.toIteration.kept path.kept⟩

theorem Round.dataChoice [Separate σ] [StackModel σ]
    (h : Round root s cfg z₀ z 0x9f4 n count vs) (online : z.phase = .online)
    (packet : Payload (gpr s 10) (gpr s 13) (gpr s 15)) :
    ∃ t, CertWalk s t ∧ (Round root t cfg z₀ z 0x9b1 n count vs ∨
      ReadyReply root t cfg z₀ z n count vs) := by
  obtain ⟨p,params⟩ := h.peer online
  obtain ⟨t,skip|⟨send,seq⟩⟩ := packetResponse h.here h.access h.socket h.reach online params packet
  · exact ⟨t,skip.walk,.inl (h.afterData skip)⟩
  · exact ⟨t,send.walk,.inr ((h.afterData send).reply online seq)⟩

theorem Round.ackChoice (h : Round root s cfg z₀ z 0x9c3 n count vs) (packet : PacketAt s) :
    ∃ t, CertWalk s t ∧ (Round root t cfg z₀ z 0x9b1 n count vs ∨
      Round root t cfg z₀ z 0x9c8 n count vs ∧ PacketAt t) := by
  obtain ⟨t,path,g⟩ := ackFlag h.pos
  have keep : Keep s t [] := fun r _ => congrFun g r
  rcases path with skip | next
  · exact ⟨t,skip.walk,.inl (h.forward skip keep)⟩
  · exact ⟨t,next.walk,.inr ⟨h.forward next keep,packet.keep keep⟩⟩

end

variable {cfg : FilterConfig} {z z₀ : Socket} {n count : Nat} {vs : List CoreTransfer.Word}

open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem Round.afterAck {base a b : Slot.CPU} {ack : UInt32}
    (h : Round base a cfg z₀ z 0x9c8 n count vs)
    (retired : AfterRetire base a b cfg (onAck z ack) n vs)
    (reach : Reach cfg (onAck z ack)) : Round base b cfg z₀ (onAck z ack) 0x9f4 n count vs := by
  obtain ⟨p,params⟩ := retired.peer
  exact ⟨⟨⟨retired.access,retired.route,reach,retired.socket,h.phase,params.size,
      fun _ => ⟨p,params⟩⟩,retired.here,h.writes.join retired.writes,
    h.same.trans (.ack z ack),h.online,fun old => retired.state.trans (h.dead old)⟩,
    h.toIteration.kept retired.saved⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
