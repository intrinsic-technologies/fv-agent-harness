import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollRound
import Harness.Proofs.ProcessTransportProtectedStack
import Harness.Proofs.ProcessTransportPollProtectedFilters
import Harness.Proofs.ProcessTransportPollProtectedIp
import Harness.Proofs.ProcessTransportPollProtectedPorts
import Harness.Proofs.ProcessTransportPollProtectedTcp
import Harness.Proofs.ProcessTransportPollProtectedBranch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {i j n count : Nat} {vs : List Word}

theorem rxStatus (p : At s 0x797) :
    ∃ t, (StablePath 0 s t 0xab9 ∨ StablePath 0 s t 0xb03 ∨ StablePath 0 s t 0x7b0) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,_⟩ := (StablePath.start (top := 0) p).plain (op := op797 p.wide) 0x79b
    (pinned797 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op79b p.wide) 0xab9 0x7a1 4
    (pinned79b p.wide) pa.ip rfl rfl
  split at pb
  · exact ⟨b,.inl pb,gb.trans ga⟩
  obtain ⟨c,pc,gc,_⟩ := pb.plain (op := op7a1 p.wide) 0x7a4
    (pinned7a1 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op7a4 p.wide) 0xab9 0x7aa 4
    (pinned7a4 p.wide) pc.ip rfl rfl
  have keep := gd.trans (gc.trans (gb.trans ga))
  split at pd
  · exact ⟨d,.inl pd,keep⟩
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op7aa p.wide) 0xb03 0x7b0 8
    (pinned7aa p.wide) pd.ip rfl rfl
  refine ⟨t,.inr ?_,gt.trans keep⟩
  split at pt
  · exact .inl pt
  · exact .inr pt

private theorem countReceive [Separate σ] (p : At s 0x7b0) (access : GlobalAccess s) :
    ∃ t, At t 0x7b7 ∧ PacketStore s t 0x7b7 received (memLoad s.external received 64 + 1) :=
  packetStore (op := op7b0 p.wide) p 0x7b7 _ _ (access.write (x := received) (n := 8) (by decide))
    (by decide) (pinned7b0 p.wide) ⟨p.ip,access.write (x := received) (by decide),
      access.rmw (x := received) (by decide)⟩ rfl rfl

private theorem countDrop [Separate σ] (p : At s 0x9aa) (access : GlobalAccess s) :
    ∃ t, At t 0x9b1 ∧ PacketStore s t 0x9b1 dropped (memLoad s.external dropped 64 + 1) :=
  packetStore (op := op9aa p.wide) p 0x9b1 _ _ (access.write (x := dropped) (n := 8) (by decide))
    (by decide) (pinned9aa p.wide) ⟨p.ip,access.write (x := dropped) (by decide),
      access.rmw (x := dropped) (by decide)⟩ rfl rfl

theorem dropPacket [Separate σ] (h : Round root s cfg z₀ z 0x9aa n count vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ Round root t cfg z₀ z 0x9b1 n count vs := by
  obtain ⟨t,pt,w⟩ := countDrop h.pos h.access
  have saved : Kept s t := fun r _ => congrFun w.regs r
  exact ⟨t,w.pollNetwork (by decide) (by decide),h.toPoint.net pt (congrFun w.regs 4) saved w.change,
    h.toIteration.kept saved⟩

theorem checkStatus [Separate σ] (h : Round root s cfg z₀ z 0x797 n count vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Point root t cfg z₀ z 0xab9 n vs ∨
      Point root t cfg z₀ z 0xb03 n vs ∨ Round root t cfg z₀ z 0x7b7 n count vs) := by
  obtain ⟨a,route,ga⟩ := rxStatus h.pos
  rcases route with timeout | fail | ok
  · exact ⟨a,timeout.pollNet,.inl (h.toPoint.readOnly timeout.toProtectedPath.pollPath (congrFun ga 4) (congrFun ga 5))⟩
  · exact ⟨a,fail.pollNet,.inr (.inl (h.toPoint.readOnly fail.toProtectedPath.pollPath (congrFun ga 4) (congrFun ga 5)))⟩
  have q := h.toPoint.readOnly ok.toProtectedPath.pollPath (congrFun ga 4) (congrFun ga 5)
  obtain ⟨t,pt,w⟩ := countReceive q.pos q.access
  have saved : Kept a t := fun r _ => congrFun w.regs r
  exact ⟨t,ok.pollNet.join (w.pollNetwork (by decide) (by decide)),.inr (.inr
    ⟨q.net pt (congrFun w.regs 4) saved w.change,
      h.toIteration.kept (fun r _ => congrFun (w.regs.trans ga) r)⟩)⟩

theorem parsePacket (h : Round root s cfg z₀ z 0x7b7 n count vs) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Round root t cfg z₀ z 0x9aa n count vs ∨
      Round root t cfg z₀ z 0x8b8 n count vs ∧ PacketAt t) := by
  obtain ⟨a,path,ka⟩ := filters h.pos h.access
  rcases path with drop | pa
  · exact ⟨a,drop.pollNet,.inl (h.forward drop.toProtectedPath.pollPath ka)⟩
  have ha := h.forward pa.toProtectedPath.pollPath ka
  obtain ⟨b,path,kb⟩ := ipSize ha.pos ha.access
  rcases path with drop | ⟨pb,ip⟩
  · exact ⟨b,pa.pollNet.join drop.pollNet,.inl (ha.forward drop.toProtectedPath.pollPath kb)⟩
  have hb := ha.forward pb.toProtectedPath.pollPath kb
  have wb := pa.pollNet.join pb.pollNet
  obtain ⟨c,path,kc⟩ := ports hb.pos hb.access ip hb.buf
  rcases path with drop | ⟨pc,tcp⟩
  · exact ⟨c,wb.join drop.pollNet,.inl (hb.forward drop.toProtectedPath.pollPath kc)⟩
  have hc := hb.forward pc.toProtectedPath.pollPath kc
  have wc := wb.join pc.pollNet
  obtain ⟨t,path,kt⟩ := tcpLength hc.pos hc.access tcp
  rcases path with drop | ⟨pt,packet⟩
  · exact ⟨t,wc.join drop.pollNet,.inl (hc.forward drop.toProtectedPath.pollPath kt)⟩
  exact ⟨t,wc.join pt.pollNet,.inr ⟨hc.forward pt.toProtectedPath.pollPath kt,packet⟩⟩

theorem classifyPacket (h : Round root s cfg z₀ z 0x8b8 n count vs)
    (packet : PacketAt s) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Point root t cfg z₀ z 0xb8e n vs ∨
      (Round root t cfg z₀ z 0x8de n count vs ∧ PacketAt t ∧ z.phase = .sentSyn) ∨
      (Round root t cfg z₀ z 0x9c3 n count vs ∧ PacketAt t ∧ z.phase = .online)) := by
  obtain ⟨t,route,pkt,keep⟩ := packetBranch h.pos h.access packet
  rcases route with reset | pt
  · exact ⟨t,reset.pollNet,.inl (h.forward reset.toProtectedPath.pollPath keep).toPoint⟩
  have st := h.socket.state
  rcases h.phase with syn | online
  · rw [syn] at st
    change memLoad s.external Global.state 32 = 1 at st
    rw [ite_eq_left st] at pt
    exact ⟨t,pt.pollNet,.inr (.inl ⟨h.forward pt.toProtectedPath.pollPath keep,pkt,syn⟩)⟩
  · rw [online] at st
    have established : memLoad s.external Global.state 32 ≠ 1 := by
      change memLoad s.external Global.state 32 = 2 ∨ memLoad s.external Global.state 32 = 3 ∨
        memLoad s.external Global.state 32 = 4 at st
      rcases st with est | fin | dead
      · rw [est]; decide
      · rw [fin]; decide
      · rw [dead]; decide
    rw [ite_eq_right established] at pt
    exact ⟨t,pt.pollNet,.inr (.inr ⟨h.forward pt.toProtectedPath.pollPath keep,pkt,online⟩)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
