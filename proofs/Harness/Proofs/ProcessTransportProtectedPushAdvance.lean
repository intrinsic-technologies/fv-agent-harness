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
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Push (Head Sending Published Context Online staged)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t a b : X86.State σ} {cfg : FilterConfig} {old z : Socket}
    {params peer : Peer} {q : Queue} {mss wnd : UInt16} {ok : Bool}
    {n i j : Nat} {vs : List Word}

theorem pushTimer (p : At s 0xd79) (a : GlobalAccess s) (queue : QueueAt s q) :
    ∃ t, DepthPath 0 s t (if q.nxt.toBitVec = q.una.toBitVec then 0xd89 else 0xda8) ∧
      PushCursors t q ∧ Keep s t [0,1] := by
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) p).edit (op := opd79 p.wide) 0xd7f 1
    ((memLoad s.external Global.snd_nxt 32).setWidth 64)
    (pinnedd79 p.wide) ⟨p.ip,a.read (x := Global.snd_nxt) (by decide)⟩ rfl rfl
  have ab := a.same pb.mem
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opd7f p.wide) 0xd85 0
    ((memLoad b.external Global.snd_una 32).setWidth 64)
    (pinnedd7f p.wide) ⟨pb.ip,ab.read (x := Global.snd_una) (by decide)⟩ rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := opd85 p.wide) 0xd87
    (pinnedd85 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := opd87 p.wide) 0xda8 0xd89 5
    (pinnedd87 p.wide) pd.ip rfl rfl
  have nxt : dword c 1 = q.nxt.toBitVec := by
    unfold dword; rw [gc,gb,queue.nxt]; exact CoreTransfer.low32 _
  have una : dword c 0 = q.una.toBitVec := by
    unfold dword; rw [gc,pb.mem,queue.una]; exact CoreTransfer.low32 _
  have flags : CoreTransfer.status d = cmpSpec (dword c 1) (dword c 0) := sameFlags ed.flags
  rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF,nxt,una] at pt
  refine ⟨t,?_,⟨by unfold dword; rw [gt,gd]; exact nxt,
    by unfold dword; rw [gt,gd]; exact una⟩,?_⟩
  · by_cases eq : q.nxt.toBitVec = q.una.toBitVec
    · rw [ite_eq_left eq]; rw [beq_iff_eq.mpr eq] at pt; exact pt
    · rw [ite_eq_right eq]; rw [beq_eq_false_iff_ne.mpr eq] at pt; exact pt
  · intro i free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gd,gc,gb,setReg,free.1,free.2,ite_false]

theorem pushDeadline [Separate σ] (p : At s 0xd8e) (a : GlobalAccess s) (queue : QueueAt s q) :
    ∃ t, At t 0xda8 ∧ FlatTrack 0x100060130 s t ∧ PushCursors t q ∧ Keep s t [0,1] ∧
      Binary.Change s t Global.rto_deadline.toNat (Global.rto_deadline.toNat+8) ∧
      memLoad t.external Global.rto_deadline 64 =
        gpr s 0 + memLoad s.external Global.rto_ns 64 := by
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) p).edit (op := opd8e p.wide) 0xd95 0
    (gpr s 0 + memLoad s.external Global.rto_ns 64)
    (pinnedd8e p.wide) ⟨p.ip,a.read (x := Global.rto_ns) (by decide)⟩ rfl rfl
  have w := (a.same pb.mem).write (x := Global.rto_deadline) (n := 8) (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := opd95 p.wide) pb.toAt 0xd9c Global.rto_deadline
    (gpr b 0) w (by decide) (pinnedd95 p.wide) ⟨pb.ip,w⟩ rfl rfl
  have ac := (a.same pb.mem).keep sc.change
  obtain ⟨d,pd,gd⟩ := (DepthPath.start (top := 0) pc).edit (op := opd9c p.wide) 0xda2 1
    ((memLoad c.external Global.snd_nxt 32).setWidth 64)
    (pinnedd9c p.wide) ⟨pc.ip,ac.read (x := Global.snd_nxt) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := opda2 p.wide) 0xda8 0
    ((memLoad d.external Global.snd_una 32).setWidth 64)
    (pinnedda2 p.wide) ⟨pd.ip,(ac.same pd.mem).read (x := Global.snd_una) (by decide)⟩ rfl rfl
  refine ⟨t,pt.toAt,(FlatTrack.read (top := 0x100060130) pb).join ((FlatTrack.store sc (sc.stableNetwork (by decide) (by decide))).join (FlatTrack.read (top := 0x100060130) pt)),⟨?_,?_⟩,?_,
    ((Binary.Change.still pb.mem).then sc.change).then (.still pt.mem),?_⟩
  · unfold dword
    rw [gt,gd,loadBefore sc.change Global.snd_nxt 32 (by decide) (by decide),pb.mem,queue.nxt]
    exact CoreTransfer.low32 _
  · unfold dword
    rw [gt,pd.mem,loadBefore sc.change Global.snd_una 32 (by decide) (by decide),pb.mem,queue.una]
    exact CoreTransfer.low32 _
  · intro i free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gd,sc.regs,gb,setReg,free.1,free.2,ite_false]
  · rw [pt.mem,readBack sc.toPutBlock (by decide) (by decide),gb]; rfl

theorem pushAdvance [Separate σ] (p : At s 0xda8) (g : GlobalAccess s)
    (queue : QueueAt s q) (cap : q.buf.length ≤ capacity) (regs : PushCursors s q)
    (count : (gpr s 14).toNat = q.count mss wnd) :
    let q' := q.advance mss wnd
    ∃ t, At t 0xdb2 ∧ FlatTrack 0x100060130 s t ∧ Keep s t [14] ∧
      Binary.Change s t Global.snd_nxt.toNat (Global.snd_nxt.toNat+4) ∧
      QueueAt t q' ∧ dword t 14 = q'.nxt.toBitVec ∧ dword t 0 = q'.una.toBitVec := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opda8 p.wide) 0xdab 14
    ((dword s 14 + dword s 1).setWidth 64) (pinnedda8 p.wide) p.ip rfl rfl
  have w := (g.same pa.mem).write (x := Global.snd_nxt) (n := 4) (by decide)
  obtain ⟨t,pt,st⟩ := packetStore (op := opdab p.wide) pa.toAt 0xdb2 Global.snd_nxt
    (dword a 14) w (by decide) (pinneddab p.wide) ⟨pa.ip,w⟩ rfl rfl
  have val : dword a 14 = memLoad s.external Global.snd_nxt 32 + BitVec.ofNat 32 (q.count mss wnd) := by
    have cnt : dword s 14 = BitVec.ofNat 32 (q.count mss wnd) := by
      rw [← count,BitVec.ofNat_toNat]; rfl
    have add : dword a 14 = dword s 14 + dword s 1 := by
      unfold dword
      rw [ga]
      exact CoreTransfer.low32 _
    rw [add,regs.nxt,queue.nxt,cnt,BitVec.add_comm]
  have delta := (Binary.Change.still pa.mem).then st.change
  have eq := readBack st.toPutBlock (by decide) (by decide)
  have qa := queue.advance cap delta mss wnd (eq.trans val)
  refine ⟨t,pt,(FlatTrack.read (top := 0x100060130) pa).join (FlatTrack.store st (st.stableNetwork (by decide) (by decide))),?_,delta,qa,?_,?_⟩
  · intro i free
    simp only [List.mem_singleton] at free
    simp only [st.regs,ga,setReg,free,ite_false]
  · unfold dword
    rw [st.regs]
    exact eq.symm.trans qa.nxt
  · unfold dword; rw [st.regs,ga]; exact regs.una

theorem pushAgain [StackModel σ] (p : At s 0xdb2) (g : GlobalAccess s)
    (queue : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (next : dword s 14 = q.nxt.toBitVec) (base : dword s 0 = q.una.toBitVec) :
    ∃ t, DepthPath 0 s t (if q.flight < q.buf.length then 0xd35 else 0xdd1) ∧
      FlightAt t q ∧ Keep s t [0,2,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opdb2 p.wide) 0xdb5 2
    ((dword s 14).setWidth 64) (pinneddb2 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opdb5 p.wide) 0xdb7 2
    ((dword a 2 - dword a 0).setWidth 64) (pinneddb5 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opdb7 p.wide) 0xdbe 0
    (memLoad b.external Global.snd_len 64)
    (pinneddb7 p.wide) ⟨pb.ip,(g.same pb.mem).read (x := Global.snd_len) (by decide)⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opdbe p.wide) 0xdc1 7
    ((dword c 14).setWidth 64) (pinneddbe p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opdc1 p.wide) 0xdc4
    (pinneddc1 p.wide) pd.ip rfl rfl
  obtain ⟨x,px,gx⟩ := pe.branch (op := opdc4 p.wide) 0xd35 0xdca 7
    (pinneddc4 p.wide) pe.ip rfl rfl
  have seq : dword d 7 = q.nxt.toBitVec := by
    have h : dword c 14 = q.nxt.toBitVec := by unfold dword; rw [gc,gb,ga]; exact next
    unfold dword; rw [gd,h]; exact CoreTransfer.low32 _
  have used : (gpr d 2).toNat = q.flight := by
    have va : dword a 2 = q.nxt.toBitVec := by
      unfold dword; rw [ga,next]; exact CoreTransfer.low32 _
    have vb : dword a 0 = q.una.toBitVec := by unfold dword; rw [ga]; exact base
    rw [gd,gc,gb,va,vb]
    change ((q.nxt.toBitVec - q.una.toBitVec).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]; rfl
  have len : (gpr d 0).toNat = q.buf.length := by
    rw [gd,gc,pb.mem,queue.len]
    change (BitVec.ofNat 64 q.buf.length).toNat = _
    unfold capacity at cap
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cmp : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 2) := sameFlags ee.flags
  rw [CoreTransfer.cond,condHolds_7,cmp,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,len,used] at px
  have endPath : ∃ t, DepthPath 0 s t (if q.flight < q.buf.length then 0xd35 else 0xdd1) ∧
      gpr t = gpr d := by
    by_cases more : q.flight < q.buf.length
    · rw [ite_eq_left more]
      rw [decide_eq_false (Nat.not_le_of_gt more)] at px
      exact ⟨x,px,gx.trans ge⟩
    rw [ite_eq_right more]
    rw [decide_eq_true (Nat.le_of_not_lt more)] at px
    obtain ⟨t,pt,gt,_⟩ := px.plain (op := opdca p.wide) 0xdd1
      (pinneddca p.wide) px.ip rfl rfl
    exact ⟨t,pt,gt.trans (gx.trans ge)⟩
  obtain ⟨t,pt,gt⟩ := endPath
  refine ⟨t,pt,⟨by unfold dword; rw [gt]; exact seq,by rw [gt,used],by rw [gt,len]⟩,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [gt,gd,gc,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]

theorem nextHead [Separate σ] [StackModel σ]
    (h : Published root s cfg old z params 0xda8 n vs) (regs : PushCursors s z.q) :
    ∃ t, FlatTrack 0x100060130 s t ∧
      Head root t cfg old (_root_.Harness.Proofs.Headline.Transport.push cfg z params) params n vs := by
  have queue : QueueAt s z.q := h.ctx.socket.queue h.ctx.online
  have cap : z.q.buf.length ≤ capacity := h.ctx.cap
  obtain ⟨a,pa,wa,ka,da,qa,nxt,una⟩ := pushAdvance (mss := params.peerMss) (wnd := params.peerWnd)
    h.frame.here h.ctx.access queue cap regs h.count
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have high := h.frame.frame.bank.free.low
  have depth := h.frame.sp
  have above : 0x100060128 ≤ Binary.floor := by decide
  have fa : PushFrame root a 0xdb2 n vs :=
    ⟨⟨pa.mapped,pa.wide,pa.ready,pa.ip,h.frame.frame.bank.next sp da
      (Nat.le_trans (by decide) high)⟩,by rw [sp]; exact depth,
      (ka 13 (by decide)).trans h.frame.keep,(ka 3 (by decide)).trans h.frame.zero⟩
  have ca := h.ctx.advanced da (by omega) qa
  let cur := z.q.advance params.peerMss params.peerWnd
  have limit : cur.buf.length ≤ capacity := cap
  obtain ⟨t,pt,flight,kt⟩ := pushAgain (q := cur) fa.here ca.access qa limit nxt una
  have ft := fa.same (ordinaryPath pt) kt
  refine ⟨t,wa.join (FlatTrack.read (top := 0x100060130) pt),ca.same pt.mem,?_⟩
  by_cases live : cur.flight < cur.buf.length
  · rw [ite_eq_left live] at ft
    exact .inr ⟨ft,flight,(kt 12 (by decide)).trans ((ka 12 (by decide)).trans h.base),
      (kt 15 (by decide)).trans ((ka 15 (by decide)).trans h.limit),live⟩
  · rw [ite_eq_right live] at ft
    exact .inl ft

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
