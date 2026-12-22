import Harness.Proofs.ProcessTransportPushNext

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ]
    {root s a b : X86.State σ} {cfg : FilterConfig} {old z : Socket}
    {params : Peer} {n j : Nat} {vs : List Word}

theorem Head.enter [Separate σ] [StackModel σ] (frame : Fr s 0xceb (n+25) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (socket : SocketAt s z) (peer : PeerAt s params)
    (online : z.phase = .online) (reach : Reach cfg z) :
    ∃ t, CertWalk s t ∧ Head s t cfg z z params n vs ∧ s.RIP ≠ t.RIP := by
  have ctx := Context.start access route socket peer online reach
  obtain ⟨t,path,d,branch⟩ := pushEnter frame access socket online ctx.cap
  refine ⟨t,path,⟨ctx.stack d ?_ ?_ (Nat.le_refl _),branch⟩,?_⟩
  · rcases branch with q | ⟨q,_⟩ <;> exact q.frame.bank.free.low
  · rcases branch with q | ⟨q,_⟩ <;> have := q.sp <;> omega
  · rcases branch with q | ⟨q,_⟩ <;> rw [frame.rip,q.frame.rip] <;> decide

structure Sending (root s : X86.State σ) (cfg : FilterConfig) (old z : Socket)
    (params : Peer) (n : Nat) (vs : List Word) : Prop where
  frame : PushFrame root s 0xd70 n vs
  ctx : Context root s cfg old z params
  regs : PushRegs s z.q params
  positive : 0 < z.q.count params.peerMss params.peerWnd
  base : gpr s 12 = Global.sndbuf
  limit : gpr s 15 = 32768
  count : (gpr s 14).toNat = z.q.count params.peerMss params.peerWnd

theorem Head.choose [StackModel σ] (h : Head root s cfg old z params n (pcAt j :: vs))
    (reach : Reach cfg z) (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    (∃ t, CertWalk s t ∧ Online root t j vs cfg old z) ∨
    (∃ t, CertWalk s t ∧ Sending root t cfg old z params n (pcAt j :: vs)) := by
  rcases h.branch with q | ⟨q,ready⟩
  · exact .inl (h.ctx.leave true q (by simp) reach limit safe)
  rcases pushDecision q.here h.ctx.access h.ctx.peer ready with
    ⟨a,pa,ka⟩ | ⟨a,pa,ka,regs,count,pos⟩
  · obtain ⟨t,path,result⟩ := (h.ctx.same pa.mem).leave true (q.same pa ka)
      (by simp) reach limit safe
    exact .inl ⟨t,pa.walk.join path,result⟩
  · exact .inr ⟨a,pa.walk,q.same pa ka,h.ctx.same pa.mem,regs,pos,
      (ka 12 (by decide)).trans ready.base,(ka 15 (by decide)).trans ready.limit,count⟩

theorem Sending.success (h : Sending root s cfg old z params n vs)
    (call : PushCall s a n (pushSlots root vs)) (reach : Reach cfg z)
    (ans : SendResult a b 0xd75 (pushSlots root vs) cfg true) :
    ∃ t, CertWalk b t ∧ Published root t cfg old z params 0xd79 n vs := by
  obtain ⟨t,path,q,saved,ctx,_⟩ := h.ctx.sent h.frame call reach ans
  exact ⟨t,path.walk,q,ctx,(saved 12 (by decide)).trans h.base,
    (saved 15 (by decide)).trans h.limit,by rw [saved 14 (by decide),h.count]⟩

theorem Sending.failure [StackModel σ] (h : Sending root s cfg old z params n (pcAt j :: vs))
    (call : PushCall s a n (pushSlots root (pcAt j :: vs))) (reach : Reach cfg z)
    (ans : SendResult a b 0xd75 (pushSlots root (pcAt j :: vs)) cfg false)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ t, CertWalk b t ∧ Online root t j vs cfg old z := by
  obtain ⟨t,path,q,_,ctx,dead⟩ := h.ctx.sent h.frame call reach ans
  obtain ⟨u,tail,result⟩ := ctx.leave false q dead reach limit safe
  exact ⟨u,path.walk.join tail,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
