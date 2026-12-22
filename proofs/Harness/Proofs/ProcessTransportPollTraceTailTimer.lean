import Harness.Proofs.ProcessTransportPollTraceTailCheck
import Harness.Proofs.ProcessTransportPollRewind

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {n : Nat} {vs : List Word}

private theorem protectedRewind (p : At s 0xb36) (access : GlobalAccess s)
    (socket : SocketAt s z) (online : z.phase = .online) (reach : Reach cfg z) :
    ∃ t, At t 0xb42 ∧ ProtectedWalk s t ∧ StableWalk floor s t ∧ Keep s t [0] ∧
      Binary.Change s t snd_nxt.toNat (snd_nxt.toNat+4) ∧
      SocketAt t (_root_.Harness.Proofs.Headline.Transport.step cfg z (.poll .timeout)) ∧ Reach cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z (.poll .timeout)) := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := floor) p).edit (op := opb36 p.wide) 0xb3c 0
    ((memLoad s.external snd_una 32).setWidth 64) (pinnedb36 p.wide)
    ⟨p.ip,access.read (x := snd_una) (by decide)⟩ rfl rfl
  have slot : DataWritable a snd_nxt 4 := (access.same pa.mem).write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := opb3c p.wide) pa.toAt 0xb42 snd_nxt (dword a 0) slot
    (by decide) (pinnedb3c p.wide) ⟨pa.ip,slot⟩ rfl rfl
  have delta : Binary.Change s t snd_nxt.toNat (snd_nxt.toNat + 4) :=
    (Binary.Change.still pa.mem).then w.change
  have value : memLoad t.external snd_nxt 32 = memLoad s.external snd_una 32 := by
    rw [readBack w.toPutBlock (by decide) (by decide),dword,ga]
    change ((memLoad s.external snd_una 32).setWidth 64).setWidth 32 = _
    simp
  have queue := (socket.queue online).rewind reach.tracked.valid.1 delta value
  refine ⟨t,pt,pa.safe.join (w.network (by decide) (by decide)),
    pa.stable.join (.change w.next w.change (by decide)),?_,delta,?_,.next (.poll .timeout) reach online⟩
  · intro j free
    rw [w.regs,ga,setReg,ite_eq_right (by simpa using free)]
  · change SocketAt t { z with q := z.q.rewind }
    refine ⟨(loadAcross (x := net_stats) (bits := 64) delta (by decide) (.inr (by decide))).trans socket.tx,
      ?_,fun h => (loadAcross (x := lport) (bits := 16) delta (by decide) (.inl (by decide))).trans
        (socket.port h),
      fun h => (loadAcross (x := iss) (bits := 32) delta (by decide) (.inl (by decide))).trans
        (socket.iss h),?_,fun _ => queue⟩
    · unfold StateAt
      rw [loadAcross (x := Global.state) (bits := 32) delta (by decide) (.inr (by decide))]
      exact socket.state
    · simp [online]

theorem Point.traceRewind (h : Point root s cfg z₀ z 0xb36 n vs) (online : z.phase = .online) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      Point root t cfg z₀ (pollOnce cfg z .timeout) 0xb42 n vs := by
  obtain ⟨t,pt,path,stable,k,delta,sock,reach⟩ := protectedRewind h.pos h.access h.socket online h.reach
  have saved : Kept s t := fun j hj => k j
    ((show ∀ r ∈ preserved, r ∉ ([0] : List Reg) by decide) j hj)
  obtain ⟨peer,params⟩ := h.peer online
  have params' := params.keep delta (by decide)
  exact ⟨t,path,stable.mono h.high,⟨h.access.keep delta,h.route.keep delta (by decide),reach,sock,.inr online,
    params'.size,fun _ => ⟨peer,params'⟩⟩,
    h.here.net pt (k 4 (by decide)) saved delta,h.writes.join (.net delta h.high),
    h.same.trans (.poll cfg z .timeout),fun _ => online,
    fun dead => Dead.keep (h.dead dead) delta (.inr (by decide))⟩

theorem Point.traceBackoff (h : Point root s cfg z₀ z 0xb42 n vs) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      Point root t cfg z₀ z 0xb5f n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := (stackPtr root).toNat) h.pos).edit (op := opb42 h.pos.wide) 0xb49 0 _
    (pinnedb42 h.pos.wide) ⟨h.pos.ip,h.access.read (x := rto_ns) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opb49 pa.wide) 0xb4c 0 _
    (pinnedb49 pa.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opb4c pb.wide) 0xb51 1 _
    (pinnedb4c pb.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,_⟩ := pc.plain (op := opb51 pc.wide) 0xb54
    (pinnedb51 pc.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := opb54 pd.wide) 0xb58 0
    (if cond d 3 then gpr d 1 else gpr d 0) (pinnedb54 pd.wide) pd.ip rfl rfl
  have qe := h.readOnly pe.toProtectedPath.pollPath (by change gpr e 4 = _; rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl)
  have slot : DataWritable e rto_ns 8 := qe.access.write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := opb58 pe.wide) pe.toAt 0xb5f rto_ns
    (gpr e 0) slot (by decide) (pinnedb58 pe.wide) ⟨pe.ip,slot⟩ rfl rfl
  exact ⟨t,pe.safe.join (w.network (by decide) (by decide)),
    pe.stable.join (.change w.next w.change (Nat.le_trans (by decide) h.high)),
    qe.net pt (congrFun w.regs 4) (fun j _ => congrFun w.regs j) w.change⟩

theorem Point.traceSetDeadline (h : Point root s cfg z₀ z 0xb64 n vs) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      Point root t cfg z₀ z 0xb72 n vs := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := (stackPtr root).toNat) h.pos).edit (op := opb64 h.pos.wide) 0xb6b 0 _
    (pinnedb64 h.pos.wide) ⟨h.pos.ip,h.access.read (x := rto_ns) (by decide)⟩ rfl rfl
  have qa := h.readOnly pa.toProtectedPath.pollPath (by change gpr a 4 = _; rw [ga]; rfl) (by rw [ga]; rfl)
  have slot : DataWritable a rto_deadline 8 := qa.access.write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := opb6b pa.wide) pa.toAt 0xb72 rto_deadline
    (gpr a 0) slot (by decide) (pinnedb6b pa.wide) ⟨pa.ip,slot⟩ rfl rfl
  exact ⟨t,pa.safe.join (w.network (by decide) (by decide)),
    pa.stable.join (.change w.next w.change (Nat.le_trans (by decide) h.high)),
    qa.net pt (congrFun w.regs 4) (fun j _ => congrFun w.regs j) w.change⟩

omit [Separate σ] in
theorem Point.tracePushStatus (q : Point root s cfg z₀ z 0xb77 n vs)
    (failed : (dword s 0).msb = true → Dead s) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr root).toNat s t ∧
      (Point root t cfg z₀ z 0xb7b n vs ∨ Failed root t cfg z₀ z n vs) := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := (stackPtr root).toNat) q.pos).plain (op := opb77 q.pos.wide) 0xb79
    (pinnedb77 q.pos.wide) q.pos.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opb79 pa.wide) 0xb1b 0xb7b 8
    (pinnedb79 pa.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb :=
    ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sf,BitVec.and_self] at pt
  have qt := q.readOnly pt.toProtectedPath.pollPath (congrFun (gt.trans ga) 4) (congrFun (gt.trans ga) 5)
  refine ⟨t,pt.safe,pt.stable,?_⟩
  split at qt
  · rename_i neg
    exact .inr ⟨qt.here,qt.writes,qt.same,qt.access,qt.route,qt.reach,qt.phase,qt.online,
      fun live => ⟨qt.socket,qt.peer live⟩,by unfold Dead; rw [pt.mem]; exact failed neg⟩
  · exact .inl qt

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
