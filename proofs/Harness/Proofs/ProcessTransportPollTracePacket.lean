import Harness.Proofs.ProcessTransportPollTraceWindow
import Harness.Proofs.ProcessTransportPollTraceReply
import Harness.Proofs.ProcessTransportPollProtectedRound
import Harness.Proofs.ProcessTransportPollProtectedDispatch
import Harness.Proofs.ProcessTransportPollProtectedOnlineData
import Harness.Proofs.ProcessTransportPollProtectedError

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t d j count : Nat} {root s u : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {peer : Peer} {vs : List CoreTransfer.Word}

theorem Replay.synPacket (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Round root s cfg z₀ z 0x8de (d+26) count vs)
    (packet : PacketAt s) (syn : z.phase = .sentSyn) :
    Progress r k i t (stackPtr root).toNat cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := handshake q packet syn
  have dest : a.RIP.toNat < 0x100004c6e := by
    rcases result with skip | invalid | send
    · rw [skip.pos.ip]; decide
    · rw [invalid.pos.ip]; decide
    · rw [position send.here]; decide
  refine Guarded.bind
    (e.network ki it before walk (by rw [q.pos.ip]; decide) dest) ?_
  intro j ij jt _ ha
  rcases result with skip | invalid | send
  · exact current jt ha skip.reach (.inl skip)
  · obtain ⟨b,err,back⟩ := mssFailure invalid
    refine Guarded.bind (e.network (Nat.le_trans ki ij) jt ha err
      (by rw [invalid.pos.ip]; decide) (by rw [position back.here]; decide)) ?_
    intro l _ lt _ hb
    exact current lt hb back.reach (.inr (.inr back))
  · exact e.emit (Nat.le_trans ki ij) jt ha send

theorem Replay.establishedPacket (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Round root s cfg z₀ z 0x9c3 (d+26) count vs)
    (packet : PacketAt s) (online : z.phase = .online) :
    Progress r k i t (stackPtr root).toNat cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := ackChoice q packet
  have dest : a.RIP.toNat < 0x100004c6e := by
    rcases result with skip | ⟨ack,_⟩
    · rw [skip.pos.ip]; decide
    · rw [ack.pos.ip]; decide
  refine Guarded.bind
    (e.network ki it before walk (by rw [q.pos.ip]; decide) dest) ?_
  intro j ij jt _ ha
  rcases result with skip | ⟨ack,pkt⟩
  · exact current jt ha skip.reach (.inl skip)
  obtain ⟨peer,params⟩ := ack.peer online
  refine Guarded.bind
    (e.retire (d := d+16) (Nat.le_trans ki ij) jt ha ack.reach ack.here
      ack.access ack.route ack.socket online params pkt) ?_
  rintro l jl lt _ ⟨b,v,hb,reach,retired⟩
  have next := ack.afterAck (ack := v) retired reach
  obtain ⟨c,path,res⟩ := dataChoice next online retired.packet
  have destC : c.RIP.toNat < 0x100004c6e := by
    rcases res with skip | send
    · rw [skip.pos.ip]; decide
    · rw [position send.here]; decide
  refine Guarded.bind (e.network (by omega) lt hb path
    (by rw [next.pos.ip]; decide) destC) ?_
  intro m lm mt _ hc
  rcases res with skip | send
  · exact current mt hc skip.reach (.inl skip)
  · exact e.emit (by omega) mt hc send

theorem Replay.packet (e : Replay r k t root) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (q : Round root s cfg z₀ z 0x8b8 (d+26) count vs)
    (pkt : PacketAt s) : Progress r k i t (stackPtr root).toNat cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨a,walk,result⟩ := classifyPacket q pkt
  have dest : a.RIP.toNat < 0x100004c6e := by
    rcases result with reset | ⟨syn,_,_⟩ | ⟨data,_,_⟩
    · rw [reset.pos.ip]; decide
    · rw [syn.pos.ip]; decide
    · rw [data.pos.ip]; decide
  refine Guarded.bind
    (e.network ki it before walk (by rw [q.pos.ip]; decide) dest) ?_
  intro j ij jt _ ha
  rcases result with reset | ⟨syn,ps,opening⟩ | ⟨data,pd,online⟩
  · obtain ⟨b,err,back⟩ := resetFailure reset
    refine Guarded.bind (e.network (Nat.le_trans ki ij) jt ha err
      (by rw [reset.pos.ip]; decide) (by rw [position back.here]; decide)) ?_
    intro l _ lt _ hb
    exact current lt hb back.reach (.inr (.inr back))
  · exact e.synPacket (Nat.le_trans ki ij) jt ha syn ps opening
  · exact e.establishedPacket (Nat.le_trans ki ij) jt ha data pd online

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
