import Harness.Proofs.ProcessTransportPushEnter
import Harness.Proofs.ProcessTransportSendResult
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t u : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

structure PushCall (s t : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  frame : Fr t 0x3f4 (n+19) (pcAt 0xd75 :: vs)
  cert : CertStep s t
  saved : Keep s t [4]
  sp : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem PushCall.low (q : PushCall s t n vs) :
    Binary.floor ≤ (stackPtr s).toNat - 8 := by
  have := q.frame.bank.free.low
  have := q.sp
  omega

theorem pushCall [StackModel σ] [Separate σ] (q : PushFrame root s 0xd70 n vs)
    (g : GlobalAccess s) (route : SendRoute s cfg) (soc : SocketAt s z)
    (pa : PeerAt s peer) (reach : Reach cfg z) (online : z.phase = .online)
    (regs : PushRegs s z.q peer) (positive : 0 < z.q.count peer.peerMss peer.peerWnd) :
    let bytes := z.q.bytes peer.peerMss peer.peerWnd
    ∃ t, PushCall s t n (pushSlots root vs) ∧ GlobalAccess t ∧ SendRoute t cfg ∧
      SocketAt t z ∧ PeerAt t peer ∧ SendArgs t (dataStamp z peer) bytes ∧
      StampAt t (dataStamp z peer) ∧
      Segment cfg z (.send peer) (JobChannel.Network.TCP.packet cfg (dataStamp z peer) bytes) := by
  have p := q.here
  obtain ⟨t,e⟩ := p.call q.frame.bank.room 0x3f4 0xd75 0xfffff67f (pinnedd70 p.wide)
    rfl rfl (by decide)
  obtain ⟨frame,d,delta⟩ := Clock.pushedFrame q.frame e
  have c := CertStep.ofStep p (opd70 p.wide) ⟨p.ip,q.frame.bank.room⟩ (pinnedd70 p.wide)
    (by decide) (by rw [e.rip]; decide) e.step
  have call : PushCall s t n (pushSlots root vs) := ⟨frame,c,e.keep,d.rsp,delta⟩
  have valid := reach.tracked.valid
  have atT := soc.keep valid.1 delta (.above (Nat.le_trans (by decide) call.low))
  have pt := pa.keep delta
    ⟨.inl (Nat.le_trans (by decide) call.low),.inl (Nat.le_trans (by decide) call.low),
     .inl (Nat.le_trans (by decide) call.low),.inl (Nat.le_trans (by decide) call.low)⟩
  have args : PushRegs t z.q peer := by
    refine ⟨?_,(e.keep 6 (by decide)).trans regs.flags,(e.keep 2 (by decide)).trans regs.data,?_⟩
    · unfold dword; rw [e.keep 7 (by decide)]; exact regs.seq
    · rw [e.keep 1 (by decide),regs.len]
  refine ⟨t,call,g.keep delta,route.keep delta (Nat.le_trans (by decide) call.low),atT,pt,?_⟩
  exact pushPacket (g.keep delta) atT online pt args valid.1 valid.2.1 positive

end JobChannel.HTTPS.Agent.ServiceElf.Transport
