import Harness.Proofs.ProcessTransportPushContext
import Harness.Proofs.ProcessTransportPushTimer
import Harness.Proofs.ProcessTransportPollClockCert

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t a b : X86.State σ} {cfg : FilterConfig} {old z : Socket}
    {params : Peer} {i j n : Nat} {vs : List Word}

structure Published (root s : X86.State σ) (cfg : FilterConfig) (old z : Socket)
    (params : Peer) (i n : Nat) (vs : List Word) : Prop where
  frame : PushFrame root s i n vs
  ctx : Context root s cfg old (staged cfg z params) params
  base : gpr s 12 = Global.sndbuf
  limit : gpr s 15 = 32768
  count : (gpr s 14).toNat = z.q.count params.peerMss params.peerWnd

theorem Published.same (h : Published root s cfg old z params i n vs)
    (p : CertPath s t j) (k : Keep s t [0,1]) :
    Published root t cfg old z params j n vs :=
  ⟨h.frame.same p k,h.ctx.same p.mem,(k 12 (by decide)).trans h.base,
    (k 15 (by decide)).trans h.limit,by rw [k 14 (by decide),h.count]⟩

theorem Published.setTimer [Separate σ] (h : Published root s cfg old z params 0xd8e n vs) :
    ∃ t, CertWalk s t ∧ Published root t cfg old z params 0xda8 n vs ∧ PushCursors t z.q := by
  have queue : QueueAt s z.q := h.ctx.socket.queue h.ctx.online
  obtain ⟨t,pt,path,regs,k,d,_⟩ := pushDeadline h.frame.here h.ctx.access queue
  have sp : stackPtr t = stackPtr s := k 4 (by decide)
  have free := h.frame.frame.bank.free.low
  have depth := h.frame.sp
  have hi : Global.rto_deadline.toNat + 8 ≤ Binary.floor := by decide
  have bound : 0x100060128 ≤ Binary.floor := by decide
  have next : PushFrame root t 0xda8 n vs :=
    ⟨⟨pt.mapped,pt.wide,pt.ready,pt.ip,h.frame.frame.bank.next sp d (by omega)⟩,
      by rw [sp]; exact depth,(k 13 (by decide)).trans h.frame.keep,(k 3 (by decide)).trans h.frame.zero⟩
  exact ⟨t,path,⟨next,h.ctx.timer d (by omega),(k 12 (by decide)).trans h.base,
    (k 15 (by decide)).trans h.limit,by rw [k 14 (by decide),h.count]⟩,regs⟩

theorem Published.timer [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (h : Published root s cfg old z params 0xd79 n vs) :
    (∃ t, CertWalk s t ∧ Published root t cfg old z params 0xda8 n vs ∧ PushCursors t z.q) ∨
    (∃ x y a, CertWalk s x ∧ CertClockCall x y a 0xd8e ∧
      ∀ b value, env.syscall a b → Clock.Response a b value →
        ∃ t, CertWalk b t ∧ Published root t cfg old z params 0xda8 n vs ∧ PushCursors t z.q) := by
  have queue : QueueAt s z.q := h.ctx.socket.queue h.ctx.online
  obtain ⟨x,px,regs,k⟩ := pushTimer h.frame.here h.ctx.access queue
  by_cases fresh : z.q.nxt.toBitVec = z.q.una.toBitVec
  · rw [ite_eq_left fresh] at px
    have hx := h.same px k
    obtain ⟨y,call⟩ := px.toAt.call hx.frame.frame.bank.room 0x164 0xd8e 0xfffff3d6
      (pinnedd89 px.wide) rfl rfl (by decide)
    have edge := CertStep.ofStep px.toAt (opd89 px.wide) ⟨px.ip,hx.frame.frame.bank.room⟩
      (pinnedd89 px.wide) (by decide) (by rw [call.rip]; decide) call.step
    obtain ⟨a,request⟩ := certClockCall (n := n+14) hx.frame.frame call edge
    refine .inr ⟨x,y,a,px.walk,request,?_⟩
    intro b value sys resp
    obtain ⟨u,back⟩ := request.resume hx.frame.frame sys resp
    have depth := hx.frame.sp
    have frame : PushFrame root u 0xd8e n vs :=
      ⟨back.frame,by rw [back.sp]; exact depth,(back.saved 13 (by decide)).trans hx.frame.keep,
        (back.saved 3 (by decide)).trans hx.frame.zero⟩
    have hu : Published root u cfg old z params 0xd8e n vs :=
      ⟨frame,hx.ctx.stack back.delta request.room (by omega) (by omega),
        (back.saved 12 (by decide)).trans hx.base,(back.saved 15 (by decide)).trans hx.limit,
        by rw [back.saved 14 (by decide),hx.count]⟩
    obtain ⟨t,path,ht,cursors⟩ := hu.setTimer
    exact ⟨t,back.cert.join path,ht,cursors⟩
  · rw [ite_eq_right fresh] at px
    exact .inl ⟨x,px.walk,h.same px k,regs⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
