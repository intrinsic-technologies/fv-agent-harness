import Harness.Proofs.ProcessTransportPollJournalAdvance
import Harness.Proofs.ProcessTransportPollJournalWindow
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

variable {r : KernelRun} {origin k n t d count : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Round.journalSynPacket (q : Round root s cfg z₀ z 0x8de (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s)
    (packet : PacketAt s) (syn : z.phase = .sentSyn) :
    JournalAdvance origin r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.handshake packet syn
  have dest : JournalTarget a.RIP := by
    rcases result with a₁ | a₂ | a₃
    · exact a₁.journalTarget
    · exact a₂.journalTarget
    · exact a₃.journalTarget
  refine e.follow h walk dest ?_
  intro j ha
  rcases result with skip | invalid | send
  · exact JournalAdvance.here ha (.inl skip)
  · obtain ⟨b,err,back⟩ := mssFailure invalid
    exact e.follow ha err back.journalTarget (fun hb => JournalAdvance.here hb (.inr (.inr back)))
  · exact send.journalEmit e ha

theorem Round.journalEstablishedPacket (q : Round root s cfg z₀ z 0x9c3 (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s)
    (packet : PacketAt s) (online : z.phase = .online) :
    JournalAdvance origin r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.ackChoice packet
  have dest : JournalTarget a.RIP := by
    rcases result with a₁ | ⟨a₂,_⟩
    · exact a₁.journalTarget
    · exact a₂.journalTarget
  refine e.follow h walk dest ?_
  intro j ha
  rcases result with skip | ⟨ack,pkt⟩
  · exact JournalAdvance.here ha (.inl skip)
  obtain ⟨peer,params⟩ := ack.peer online
  rcases journalAck (d := d+16) ha e.horizon e.run e.view e.dispatch ack.here
      ack.access ack.route ack.socket online params pkt with done | ⟨l,b,v,le,hb,retired,quiet⟩
  · exact .inl done
  have next := ack.afterAck retired hb.reach
  obtain ⟨c,path,res⟩ := next.dataChoice online retired.packet
  have destC : JournalTarget c.RIP := by
    rcases res with skip | send
    · exact skip.journalTarget
    · exact send.journalTarget
  refine JournalAdvance.before le quiet (e.follow hb path destC ?_)
  intro m hc
  rcases res with skip | send
  · exact JournalAdvance.here hc (.inl skip)
  · exact send.journalEmit e hc

theorem Round.journalPacket (q : Round root s cfg z₀ z 0x8b8 (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s) (pkt : PacketAt s) :
    JournalAdvance origin r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := q.classify pkt
  have dest : JournalTarget a.RIP := by
    rcases result with a₁ | ⟨a₂,_,_⟩ | ⟨a₃,_,_⟩
    · exact a₁.journalTarget
    · exact a₂.journalTarget
    · exact a₃.journalTarget
  refine e.follow h walk dest ?_
  intro j ha
  rcases result with reset | ⟨syn,ps,opening⟩ | ⟨data,pd,online⟩
  · obtain ⟨b,err,back⟩ := resetFailure reset
    exact e.follow ha err back.journalTarget (fun hb => JournalAdvance.here hb (.inr (.inr back)))
  · exact syn.journalSynPacket e ha ps opening
  · exact data.journalEstablishedPacket e ha pd online

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
