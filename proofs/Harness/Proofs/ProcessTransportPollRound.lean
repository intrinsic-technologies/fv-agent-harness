import Harness.Proofs.ProcessTransportPollPointRx
import Harness.Proofs.ProcessTransportPollRxStatus
import Harness.Proofs.ProcessTransportPollFilters
import Harness.Proofs.ProcessTransportPollBranch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i j n count : Nat} {vs : List Word}

structure Round (root s : X86.State σ) (cfg : FilterConfig) (z₀ z : Socket)
    (i n count : Nat) (vs : List Word) : Prop extends Point root s cfg z₀ z i n vs,
    Iteration s count where

theorem Round.forward {regs : List Reg} (h : Round root s cfg z₀ z i n count vs)
    (p : CertPath s t j) (keep : Keep s t regs) (rbx : (3 : Reg) ∉ regs := by decide)
    (rsp : (4 : Reg) ∉ regs := by decide) (rbp : (5 : Reg) ∉ regs := by decide)
    (r14 : (14 : Reg) ∉ regs := by decide) : Round root t cfg z₀ z j n count vs :=
  ⟨h.toPoint.readOnly p (keep 4 rsp) (keep 5 rbp),
    (keep 3 rbx).trans h.buf,by unfold dword; rw [keep 14 r14]; exact h.count⟩

theorem Round.drop [Separate σ] (h : Round root s cfg z₀ z 0x9aa n count vs) :
    ∃ t, CertWalk s t ∧ Round root t cfg z₀ z 0x9b1 n count vs := by
  obtain ⟨t,pt,w⟩ := countDrop h.pos h.access
  have saved : Kept s t := fun r _ => congrFun w.regs r
  exact ⟨t,.one w.cert,h.toPoint.net pt (congrFun w.regs 4) saved w.change,
    h.toIteration.kept saved⟩

theorem Round.status [Separate σ] (h : Round root s cfg z₀ z 0x797 n count vs) :
    ∃ t, CertWalk s t ∧ (Point root t cfg z₀ z 0xab9 n vs ∨
      Point root t cfg z₀ z 0xb03 n vs ∨ Round root t cfg z₀ z 0x7b7 n count vs) := by
  obtain ⟨a,route,ga⟩ := rxStatus h.pos
  rcases route with timeout | fail | ok
  · exact ⟨a,timeout.walk,.inl (h.toPoint.readOnly timeout (congrFun ga 4) (congrFun ga 5))⟩
  · exact ⟨a,fail.walk,.inr (.inl (h.toPoint.readOnly fail (congrFun ga 4) (congrFun ga 5)))⟩
  have q := h.toPoint.readOnly ok (congrFun ga 4) (congrFun ga 5)
  obtain ⟨t,pt,w⟩ := countReceive q.pos q.access
  have saved : Kept a t := fun r _ => congrFun w.regs r
  exact ⟨t,ok.walk.join (.one w.cert),.inr (.inr
    ⟨q.net pt (congrFun w.regs 4) saved w.change,
      h.toIteration.kept (fun r _ => congrFun (w.regs.trans ga) r)⟩)⟩

theorem Round.parse (h : Round root s cfg z₀ z 0x7b7 n count vs) :
    ∃ t, CertWalk s t ∧ (Round root t cfg z₀ z 0x9aa n count vs ∨
      Round root t cfg z₀ z 0x8b8 n count vs ∧ PacketAt t) := by
  obtain ⟨a,path,ka⟩ := filters h.pos h.access
  rcases path with drop | pa
  · exact ⟨a,drop.walk,.inl (h.forward drop ka)⟩
  have ha := h.forward pa ka
  obtain ⟨b,path,kb⟩ := ipSize ha.pos ha.access
  rcases path with drop | ⟨pb,ip⟩
  · exact ⟨b,pa.walk.join drop.walk,.inl (ha.forward drop kb)⟩
  have hb := ha.forward pb kb
  have wb := pa.walk.join pb.walk
  obtain ⟨c,path,kc⟩ := ports hb.pos hb.access ip hb.buf
  rcases path with drop | ⟨pc,tcp⟩
  · exact ⟨c,wb.join drop.walk,.inl (hb.forward drop kc)⟩
  have hc := hb.forward pc kc
  have wc := wb.join pc.walk
  obtain ⟨t,path,kt⟩ := tcpLength hc.pos hc.access tcp
  rcases path with drop | ⟨pt,packet⟩
  · exact ⟨t,wc.join drop.walk,.inl (hc.forward drop kt)⟩
  exact ⟨t,wc.join pt.walk,.inr ⟨hc.forward pt kt,packet⟩⟩

theorem Round.classify (h : Round root s cfg z₀ z 0x8b8 n count vs)
    (packet : PacketAt s) :
    ∃ t, CertWalk s t ∧ (Point root t cfg z₀ z 0xb8e n vs ∨
      (Round root t cfg z₀ z 0x8de n count vs ∧ PacketAt t ∧ z.phase = .sentSyn) ∨
      (Round root t cfg z₀ z 0x9c3 n count vs ∧ PacketAt t ∧ z.phase = .online)) := by
  obtain ⟨t,route,pkt,keep⟩ := packetBranch h.pos h.access packet
  rcases route with reset | pt
  · exact ⟨t,reset.walk,.inl (h.forward reset keep).toPoint⟩
  have st := h.socket.state
  rcases h.phase with syn | online
  · rw [syn] at st
    change memLoad s.external Global.state 32 = 1 at st
    rw [ite_eq_left st] at pt
    exact ⟨t,pt.walk,.inr (.inl ⟨h.forward pt keep,pkt,syn⟩)⟩
  · rw [online] at st
    have established : memLoad s.external Global.state 32 ≠ 1 := by
      change memLoad s.external Global.state 32 = 2 ∨ memLoad s.external Global.state 32 = 3 ∨
        memLoad s.external Global.state 32 = 4 at st
      rcases st with est | fin | dead
      · rw [est]; decide
      · rw [fin]; decide
      · rw [dead]; decide
    rw [ite_eq_right established] at pt
    exact ⟨t,pt.walk,.inr (.inr ⟨h.forward pt keep,pkt,online⟩)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
