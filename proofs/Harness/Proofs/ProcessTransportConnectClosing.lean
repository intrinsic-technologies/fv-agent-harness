import Harness.Proofs.ProcessTransportConnectWait
import Harness.Proofs.ProcessTransportConnectDrain
import Harness.Proofs.ProcessTransportConnectEntry
import Harness.Proofs.ProcessTransportConnectPackets

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {z : Socket}

theorem CloseWait.start [StackModel σ] [Separate σ]
    (h : CloseWait s cfg z) (p : Fr s 0xba6 (n+3) vs)
    (live : memLoad s.external Global.state 32 ≠ 4) :
    ∃ t pad, CertWalk s t ∧ CloseWait t cfg z ∧
      Fr t 0xbba n (pad :: gpr s 3 :: gpr s 5 :: vs) ∧
      (stackPtr t).toNat + 24 = (stackPtr s).toNat ∧
      Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat ∧ Keep s t [0,4,5] := by
  have status := h.socket.state
  rw [h.phase] at status
  have flag : memLoad s.external 0x10002f2c4 32 &&& 0xfffffffe = 2 := by
    change memLoad s.external 0x10002f2c4 32 = 2 ∨
      memLoad s.external 0x10002f2c4 32 = 3 ∨ memLoad s.external 0x10002f2c4 32 = 4 at status
    rcases status with st|st|st
    · rw [st]; decide
    · rw [st]; decide
    · exact absurd st live
  obtain ⟨u,pu,gu⟩ := closeCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (h.access.read (by decide))
  rw [flag] at pu
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu]; rfl
  obtain ⟨t,q,walk⟩ := closeSaves (n := n) (vs := vs)
    (s := u) ⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩
  have frame := q.frame
  rw [show gpr u 3 = gpr s 3 by rw [gu]; rfl,show gpr u 5 = gpr s 5 by rw [gu]; rfl] at frame
  have d := q.delta
  rw [sp] at d
  have delta := (Binary.Change.still pu.mem).then d
  refine ⟨t,gpr u 0,pu.walk.join walk,h.stack delta frame.bank.free.low,frame,
    q.sp.trans (congrArg BitVec.toNat sp),delta,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [q.keep j (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using free.2),
    gu,setReg,ite_eq_right free.1]

theorem CloseWait.timer (h : CloseWait s cfg z) (p : Fr s 0xbbf n vs) :
    let next := if z.q.una.toBitVec == z.q.nxt.toBitVec then 0xbea else 0xbd7
    ∃ t, CertPath s t next ∧ Fr t next n vs ∧ CloseWait t cfg z ∧
      gpr t 3 = gpr s 0 + 2000000000 ∧ Keep s t [0,3] := by
  obtain ⟨u,pu,gu⟩ := closeTimer ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu]; rfl
  have wait := h.same pu.mem
  have f : Fr u 0xbc9 n vs := ⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩
  obtain ⟨t,pt,q,k⟩ := drainDecision f wait.access wait.socket wait.phase
  refine ⟨t,pu.join pt,q,wait.same pt.mem,by rw [k 3 (by decide),gu]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa only [List.mem_singleton] using free.1),gu,setReg,ite_eq_right free.2]

theorem CloseWait.deadline (h : CloseWait s cfg z) (p : Fr s 0xbdc n vs) :
    let next := if (gpr s 0).toNat < (gpr s 3).toNat then 0xbe1 else 0xbea
    ∃ t, CertPath s t next ∧ Fr t next n vs ∧ CloseWait t cfg z ∧ gpr t = gpr s := by
  obtain ⟨t,pt,gt⟩ := closeDeadline ⟨p.mapped,p.ready,p.wide,p.rip⟩
  by_cases low : (gpr s 0).toNat < (gpr s 3).toNat
  · rw [decide_eq_true low] at pt
    simp only [low,ite_true]
    exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,h.same pt.mem,gt⟩
  · rw [decide_eq_false low] at pt
    simp only [low,ite_false]
    exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,h.same pt.mem,gt⟩

theorem CloseWait.poll [StackModel σ] [Separate σ] (h : CloseWait s cfg z)
    (p : Fr s 0xbe1 (n+36) vs) :
    ∃ t, EnterPoll s t 0xbe6 n vs ∧ CloseWait t cfg z ∧ gpr t 3 = gpr s 3 := by
  obtain ⟨t,call⟩ := closePoll p
  have low : floor ≤ (stackPtr s).toNat-8 := by
    have high := call.frame.bank.free.low
    have dist : (stackPtr t).toNat + 8 = (stackPtr s).toNat := call.push.rsp
    omega
  exact ⟨t,call,h.stack call.spill low,call.call.keep 3 (by decide)⟩

theorem CloseWait.afterPoll (h : CloseWait s cfg z) (p : Fr s 0xbe6 n vs) :
    let next := if dword s 0 == 0 then 0xbc9 else 0xbea
    ∃ t, CertPath s t next ∧ Fr t next n vs ∧ CloseWait t cfg z ∧ gpr t = gpr s := by
  obtain ⟨t,pt,gt⟩ := closeRepeat ⟨p.mapped,p.ready,p.wide,p.rip⟩
  exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,
    h.same pt.mem,gt⟩

theorem CloseWait.finish [Separate σ] [StackModel σ] (h : CloseWait s cfg z)
    (p : Fr s 0xbea (n+36) vs) :
    (¬ CanFinish s z ∧ ∃ t, CertPath s t 0xc11 ∧ Fr t 0xc11 (n+36) vs ∧
      CloseWait t cfg z ∧ gpr t = gpr s) ∨
    (CanFinish s z ∧ ∃ u t peer, CertPath s u 0xbfd ∧ gpr u = gpr s ∧
      ControlCall u t (n+35) vs 0xc11 z.q.nxt.toBitVec 17 ∧ CloseWait t cfg z ∧
      PeerAt t peer ∧ SendArgs t (finStamp z peer) [] ∧ StampAt t (finStamp z peer) ∧
      Segment cfg z (.fin peer.rcvNxt peer.window) (packet cfg (finStamp z peer) [])) := by
  obtain ⟨u,gu,fin|skip⟩ := finishDecision p h.access h.socket h.phase h.reach
  · obtain ⟨yes,pu,frame⟩ := fin
    have wait := h.same pu.mem
    obtain ⟨peer,atP⟩ := wait.peer
    obtain ⟨t,call,access,atT,route,atPeer,args,stamp,seg⟩ := enterFin (n := n+16)
      frame wait.access wait.reach wait.socket wait.route wait.phase atP
    exact .inr ⟨yes,u,t,peer,pu,gu,call,
      ⟨⟨access,route,atT,h.reach⟩,h.phase,peer,atPeer⟩,atPeer,args,stamp,seg⟩
  · obtain ⟨no,pu,frame⟩ := skip
    exact .inl ⟨no,u,pu,frame,h.same pu.mem,gu⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
