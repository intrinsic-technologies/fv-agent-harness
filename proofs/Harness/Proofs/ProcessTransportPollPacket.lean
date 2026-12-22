import Harness.Proofs.ProcessTransportPollAdvance
import Harness.Proofs.ProcessTransportPollOnlineData
import Harness.Proofs.ProcessTransportPollError

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d count : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Round.synPacket (q : Round root s cfg z₀ z 0x8de (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s)
    (packet : PacketAt s) (syn : z.phase = .sentSyn) :
    Advance r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.handshake packet syn
  refine e.follow h walk ?_
  intro j ha
  rcases result with skip | invalid | send
  · exact Advance.here ha (.inl skip)
  · obtain ⟨b,err,back⟩ := mssFailure invalid
    exact e.follow ha err (fun hb => Advance.here hb (.inr (.inr back)))
  · exact send.emit e ha

theorem Round.establishedPacket (q : Round root s cfg z₀ z 0x9c3 (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s)
    (packet : PacketAt s) (online : z.phase = .online) :
    Advance r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.ackChoice packet
  refine e.follow h walk ?_
  intro j ha
  rcases result with skip | ⟨ack,pkt⟩
  · exact Advance.here ha (.inl skip)
  obtain ⟨peer,params⟩ := ack.peer online
  rcases linkedAck (d := d+16) ha e.horizon e.run e.view e.dispatch ack.here
      ack.access ack.route ack.socket online params pkt with done | ⟨l,b,v,le,hb,retired,quiet⟩
  · exact .inl done
  have next := ack.afterAck retired hb.reach
  obtain ⟨c,path,res⟩ := next.dataChoice online retired.packet
  refine Advance.before le quiet (e.follow hb path ?_)
  intro m hc
  rcases res with skip | send
  · exact Advance.here hc (.inl skip)
  · exact send.emit e hc

theorem Round.packet (q : Round root s cfg z₀ z 0x8b8 (d+26) count vs)
    (e : Execution r k t) (h : Linked r k n t cfg z s) (pkt : PacketAt s) :
    Advance r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.classify pkt
  refine e.follow h walk ?_
  intro j ha
  rcases result with reset | ⟨syn,ps,opening⟩ | ⟨data,pd,online⟩
  · obtain ⟨b,err,back⟩ := resetFailure reset
    exact e.follow ha err (fun hb => Advance.here hb (.inr (.inr back)))
  · exact syn.synPacket e ha ps opening
  · exact data.establishedPacket e ha pd online

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
