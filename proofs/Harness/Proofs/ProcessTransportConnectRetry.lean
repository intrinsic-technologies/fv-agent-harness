import Harness.Proofs.ProcessTransportConnectLoop
import Harness.Proofs.ProcessTransportConnectCalls
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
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
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

private theorem countSyn (p : At s 0x396) (a : GlobalAccess s) :
    ∃ t, At t 0x3a2 ∧ CertWalk s t ∧ gpr t = gpr s ∧
      Binary.Change s t 0x10002f2f0 0x10002f2f8 ∧
      memLoad t.external 0x10002f2f0 64 = memLoad s.external 0x10002f2f0 64 +
        (if gpr s 14 == 0 then 0 else 1) := by
  obtain ⟨b,pb,gb⟩ := synCount p
  cases hz : gpr s 14 == 0 with
  | true =>
    rw [hz] at pb
    exact ⟨b,pb.toAt,pb.walk,gb,.still pb.mem,by rw [pb.mem]; simp⟩
  | false =>
    rw [hz] at pb
    have data := a.same pb.mem
    have w : DataWritable b 0x10002f2f0 8 := data.write (by decide)
    obtain ⟨t,pt,st⟩ := countRetransmit pb.toAt w (data.rmw (by decide))
    have cert := CertStep.ofStep pb.toAt (op39b p.wide)
      ⟨pb.ip,w,data.rmw (x := 0x10002f2f0) (n := 8) (by decide)⟩ (pinned39b p.wide)
      (by decide) (by rw [pt.ip]; decide) st.next
    exact ⟨t,pt,pb.walk.join (.one cert),st.regs.trans gb,
      (Binary.Change.still pb.mem).then st.change,
      by rw [readBack st rfl (by decide),pb.mem]; rfl⟩

structure Rearmed (s u : X86.State σ) (n : Nat) (vs : List Word) (sock : Socket) : Prop where
  path : CertWalk s u
  frame : Fr u 0x3ac n vs
  delta : Binary.Change s u 0x10002f2f0 0x10002f2f8
  access : GlobalAccess u
  socket : SocketAt u sock
  sp : stackPtr u = stackPtr s
  resend : gpr u 14 = gpr s 3 + 1000000000
  kept : Keep s u [3,14]
  count : memLoad u.external 0x10002f2f0 64 = memLoad s.external 0x10002f2f0 64 +
    (if gpr s 14 == 0 then 0 else 1)

theorem afterSyn (p : Fr s 0x392 n vs) (a : GlobalAccess s)
    (ok : Reach cfg sock) (atS : SocketAt s sock) (success : (dword s 0).msb = false) :
    ∃ u, Rearmed s u n vs sock := by
  obtain ⟨b,pb,gb⟩ := synReturn ⟨p.mapped,p.ready,p.wide,p.rip⟩
  rw [success] at pb
  obtain ⟨c,pc,wc,gc,dc,count⟩ := countSyn pb.toAt (a.same pb.mem)
  obtain ⟨u,pu,gu⟩ := synRearm pc
  have ch := ((Binary.Change.still pb.mem).then dc).then (.still pu.mem)
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu,gc,gb]; rfl
  refine ⟨u,pb.walk.join (wc.join pu.walk),⟨pu.mapped,p.wide,pu.ready,pu.ip,
    p.bank.next sp ch (Nat.le_trans (by decide : 0x10002f2f8 ≤ floor) p.bank.free.low)⟩,
    ch,a.keep ch,atS.keep ok.tracked.valid.1 ch (by decide),sp,?_,?_,?_⟩
  · rw [gu,gc,gb]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gu,gc,gb]
    simp only [setReg,free.1,free.2,ite_false]
  · rw [pu.mem,count,pb.mem,gb]

theorem Rearmed.poll [StackModel σ] (h : Rearmed s t (n+36) vs sock)
    (ok : Reach cfg sock) (phase : sock.phase = .sentSyn) :
    ∃ u, CertWalk s u ∧ EnterPoll t u 0x3b1 n vs ∧ GlobalAccess u ∧
      SocketAt u sock ∧ QueueAt u (Queue.start sock.seed.sequence) ∧
      gpr u 14 = gpr s 3 + 1000000000 ∧ gpr u 15 = gpr s 15 := by
  obtain ⟨u,c⟩ := connectPoll h.frame
  have high : floor ≤ (stackPtr t).toNat-8 := by
    have dep : (stackPtr u).toNat + 8 = (stackPtr t).toNat := c.push.rsp
    have low := c.frame.bank.free.low
    omega
  have atU := h.socket.keep ok.tracked.valid.1 c.spill
    (.above (Nat.le_trans (by decide) high))
  exact ⟨u,h.path.join (.one c.cert),c,h.access.keep c.spill,atU,
    atU.syn (.inr phase),(c.call.keep 14 (by decide)).trans h.resend,
    (c.call.keep 15 (by decide)).trans (h.kept 15 (by decide))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
