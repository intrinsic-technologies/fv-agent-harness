import Harness.Proofs.ProcessTransportProtectedPushDecision

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Push (Head Published Online staged)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t a b : X86.State σ} {cfg : FilterConfig} {old z : Socket}
    {params peer : Peer} {q : Queue} {mss wnd : UInt16} {ok : Bool}
    {n i j : Nat} {vs : List Word}

theorem pushTest {ok : Bool} (p : At s 0xd75)
    (value : gpr s 0 = if ok then 0 else 0xffffffff) :
    ∃ t, DepthPath 0 s t (if ok then 0xd79 else 0xdcc) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := opd75 p.wide) 0xd77
    (pinnedd75 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opd77 p.wide) 0xdcc 0xd79 8
    (pinnedd77 p.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb :=
    ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sf,BitVec.and_self,dword,value] at pt
  refine ⟨t,?_,gt.trans ga⟩
  cases ok <;> exact pt

omit [DataModel σ] in
private theorem pushCode (ok : Bool) (p : At s (if ok then 0xdd1 else 0xdcc))
    (zero : gpr s 3 = 0) :
    ∃ t, DepthPath 0 s t 0xdd3 ∧ Keep s t [0,3] ∧ gpr t 0 = if ok then 0 else 0xffffffff := by
  cases ok
  · obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opdcc p.wide) 0xdd1 3 0xffffffff
      (pinneddcc p.wide) p.ip rfl rfl
    obtain ⟨t,pt,gt⟩ := pa.edit (op := opdd1 p.wide) 0xdd3 0
      ((dword a 3).setWidth 64) (pinneddd1 p.wide) pa.ip rfl rfl
    refine ⟨t,pt,?_,by rw [gt,dword,ga]; rfl⟩
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,ga,setReg,free.1,free.2,ite_false]
  · obtain ⟨t,pt,gt⟩ := (DepthPath.start (top := 0) p).edit (op := opdd1 p.wide) 0xdd3 0
      ((dword s 3).setWidth 64) (pinneddd1 p.wide) p.ip rfl rfl
    refine ⟨t,pt,?_,by rw [gt,dword,zero]; rfl⟩
    intro j free
    have ne : j ≠ 0 := by simp at free; exact free.1
    simp only [gt,setReg,ne,ite_false]

theorem leaveFrame [StackModel σ] (ok : Bool)
    (q : PushFrame root s (if ok then 0xdd1 else 0xdcc) n (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Fr t j 0 vs ∧ Track (stackPtr root).toNat s t ∧ Kept root t ∧ stackPtr t = stackPtr root + 8 ∧
      (gpr t 0 = if ok then 0 else 0xffffffff) ∧ t.external = s.external := by
  obtain ⟨a,pa,ka,value⟩ := pushCode ok q.here q.zero
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have frame : Fr a 0xdd3 (n+20) (pushSlots root (pcAt j :: vs)) :=
    ⟨pa.mapped,pa.wide,pa.ready,pa.ip,q.frame.bank.same sp pa.mem⟩
  obtain ⟨t,pt,walk,kept,st,ans,mem⟩ := pushRestore (root := root)
    frame ((ka 13 (by decide)).trans q.keep) limit safe ordinary
  refine ⟨t,pt,(Track.read (top := (stackPtr root).toNat) pa (by have := q.sp; omega)).join
    (walk.mono (by rw [sp]; exact Nat.le_of_eq q.sp)),kept,?_,ans.trans value,mem.trans pa.mem⟩
  have depth := q.sp
  have eq : stackPtr s + 40 = stackPtr root := by
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr root).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  rw [st,sp,show (48 : Word) = 40 + 8 by decide,← BitVec.add_assoc,eq]

theorem resumeCall (c : PushCall s a n (pushSlots root vs))
    (q : PushFrame root s 0xd70 n vs) (ans : SendResult a b 0xd75 (pushSlots root vs) cfg ok) :
    ∃ t, DepthPath 0 b t (if ok then 0xd79 else 0xdcc) ∧
      PushFrame root t (if ok then 0xd79 else 0xdcc) n vs ∧
      SendWrites s t (stackPtr root).toNat 200 ∧ Kept s t := by
  have depth := c.sp
  have sp : stackPtr b = stackPtr s := by
    rw [ans.sp]
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr s).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have front := q.sp
  have stack : SendWrites s a (stackPtr root).toNat 200 :=
    .stack c.delta (Nat.le_trans (by decide) c.low) (by omega) (by omega)
  have delta : Binary.Change s b 0x10002e000 (stackPtr s).toNat :=
    (c.delta.expand (Nat.le_trans (by decide) c.low) (Nat.le_refl _)).then
      (ans.writes.toChange.expand (Nat.le_refl _) (by omega))
  have atB : At b 0xd75 := ⟨ans.frame.mapped,ans.frame.ready,ans.frame.wide,ans.frame.rip⟩
  obtain ⟨t,pt,gt⟩ := pushTest (ok := ok) atB ans.status
  have saved : Kept s t := by
    intro j hj
    have free : ∀ i ∈ preserved, i ∉ ([4] : List Reg) := by decide
    rw [gt,ans.saved j hj,c.saved j (free j hj)]
  have st : stackPtr t = stackPtr s := (show stackPtr t = stackPtr b from congrFun gt 4).trans sp
  refine ⟨t,pt,⟨⟨pt.mapped,pt.wide,pt.ready,pt.ip,
      q.frame.bank.next st (delta.then (.still pt.mem)) (Nat.le_refl _)⟩,
    by rw [st]; exact front,(saved 13 (by decide)).trans q.keep,(saved 3 (by decide)).trans q.zero⟩,
    (stack.join (ans.writes.expand (by omega) (by omega))).join (.still pt.mem),saved⟩

theorem sentContext (h : Push.Context root s cfg old z params)
    (q : PushFrame root s 0xd70 n vs) (call : PushCall s a n (pushSlots root vs))
    (reach : Reach cfg z) (ans : SendResult a b 0xd75 (pushSlots root vs) cfg ok) :
    ∃ t, DepthPath 0 b t (if ok then 0xd79 else 0xdcc) ∧
      PushFrame root t (if ok then 0xd79 else 0xdcc) n vs ∧ Kept s t ∧
      Push.Context root t cfg old (if ok then staged cfg z params else z) params ∧
      (ok = false → memLoad t.external Global.state 32 = 4) := by
  obtain ⟨u,pu,qu,_,saved⟩ := resumeCall call q ans
  have sp := q.sp
  have depth := call.sp
  have ca := h.stack call.delta call.low (by omega) (by omega)
  have cb : Push.Context root b cfg old (if ok then staged cfg z params else z) params := by
    refine ⟨ca.writes.join (ans.writes.expand (by omega) (by omega)),?_,ans.access,
      ans.route,ans.data reach ca.socket ca.online params,ans.peer ca.peer,?_,?_,
      fun e => ans.dead (ca.dead e)⟩
    · cases ok <;> exact ⟨h.fixed.seed,h.fixed.input,h.fixed.prior,h.fixed.pending⟩
    · cases ok <;> exact h.online
    · cases ok <;> exact h.cap
  refine ⟨u,pu,qu,saved,cb.same pu.mem,?_⟩
  intro failed
  rw [pu.mem,ans.state,failed]; rfl

theorem leaveContext [StackModel σ] (h : Push.Context root s cfg old z params)
    (ok : Bool) (q : PushFrame root s (if ok then 0xdd1 else 0xdcc) n (pcAt j :: vs))
    (failed : ok = false → memLoad s.external Global.state 32 = 4) (reach : Reach cfg z)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Track (stackPtr root).toNat s t ∧ Online root t j vs cfg old z := by
  obtain ⟨u,pu,path,kept,sp,val,mem⟩ := leaveFrame ok q limit safe ordinary
  have hu := h.same mem
  refine ⟨u,path,pu,sp,kept,hu.writes,hu.fixed,hu.access,hu.route,hu.socket,
    ⟨params,hu.peer⟩,hu.online,reach,?_,hu.dead⟩
  intro neg
  rw [dword,val] at neg
  rw [mem]
  apply failed
  cases ok
  · rfl
  · exact False.elim ((by decide : ¬ ((0 : Word).setWidth 32).msb = true) neg)

theorem enter [Separate σ] [StackModel σ] (frame : Fr s 0xceb (n+25) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (socket : SocketAt s z) (peer : PeerAt s params)
    (online : z.phase = .online) (reach : Reach cfg z)
    (room : Launch.Machine.srcEnd + 200 ≤ (stackPtr s).toNat) :
    ∃ t, Track (stackPtr s).toNat s t ∧ Head s t cfg z z params n vs ∧ s.RIP ≠ t.RIP := by
  have ctx := Push.Context.start access route socket peer online reach
  obtain ⟨t,path,d,branch⟩ := pushEnter frame access socket online ctx.cap room
  refine ⟨t,path,⟨ctx.stack d ?_ ?_ (Nat.le_refl _),branch⟩,?_⟩
  · rcases branch with q | ⟨q,_⟩ <;> exact q.frame.bank.free.low
  · rcases branch with q | ⟨q,_⟩ <;> have := q.sp <;> omega
  · rcases branch with q | ⟨q,_⟩ <;> rw [frame.rip,q.frame.rip] <;> decide

theorem choose [StackModel σ] (h : Head root s cfg old z params n (pcAt j :: vs))
    (reach : Reach cfg z) (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    (∃ t, Track (stackPtr root).toNat s t ∧ Online root t j vs cfg old z) ∨
    (∃ t, Track (stackPtr root).toNat s t ∧ Push.Sending root t cfg old z params n (pcAt j :: vs)) := by
  rcases h.branch with q | ⟨q,ready⟩
  · exact .inl (leaveContext h.ctx true q (by simp) reach limit safe ordinary)
  rcases pushDecision q.here h.ctx.access h.ctx.peer ready with
    ⟨a,pa,ka⟩ | ⟨a,pa,ka,regs,count,pos⟩
  · obtain ⟨t,path,result⟩ := leaveContext (h.ctx.same pa.mem) true (q.same (ordinaryPath pa) ka)
      (by simp) reach limit safe ordinary
    exact .inl ⟨t,(Track.read (top := (stackPtr root).toNat) pa (by have := q.sp; omega)).join path,result⟩
  · exact .inr ⟨a,(Track.read (top := (stackPtr root).toNat) pa (by have := q.sp; omega)),q.same (ordinaryPath pa) ka,h.ctx.same pa.mem,regs,pos,
      (ka 12 (by decide)).trans ready.base,(ka 15 (by decide)).trans ready.limit,count⟩

theorem success (h : Push.Sending root s cfg old z params n vs)
    (call : PushCall s a n (pushSlots root vs)) (reach : Reach cfg z)
    (ans : SendResult a b 0xd75 (pushSlots root vs) cfg true) :
    ∃ t, Track (stackPtr root).toNat b t ∧ Published root t cfg old z params 0xd79 n vs := by
  obtain ⟨t,path,q,saved,ctx,_⟩ := sentContext h.ctx h.frame call reach ans
  exact ⟨t,(Track.read (top := (stackPtr root).toNat) path (by rw [← path.sp]; have := q.sp; omega)),q,ctx,(saved 12 (by decide)).trans h.base,
    (saved 15 (by decide)).trans h.limit,by rw [saved 14 (by decide),h.count]⟩

theorem failure [StackModel σ] (h : Push.Sending root s cfg old z params n (pcAt j :: vs))
    (call : PushCall s a n (pushSlots root (pcAt j :: vs))) (reach : Reach cfg z)
    (ans : SendResult a b 0xd75 (pushSlots root (pcAt j :: vs)) cfg false)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) (ordinary : ProtectedOffset j) :
    ∃ t, Track (stackPtr root).toNat b t ∧ Online root t j vs cfg old z := by
  obtain ⟨t,path,q,_,ctx,dead⟩ := sentContext h.ctx h.frame call reach ans
  obtain ⟨u,tail,result⟩ := leaveContext ctx false q dead reach limit safe ordinary
  exact ⟨u,(Track.read (top := (stackPtr root).toNat) path (by rw [← path.sp]; have := q.sp; omega)).join tail,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
