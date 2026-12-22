import Harness.Proofs.ProcessTransportPushCycle
import Harness.Proofs.ProcessTransportProtectedIdle
import Harness.Proofs.ProcessTransportProtectedStableStack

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

theorem pushFlight (p : At s 0xd0a) (access : GlobalAccess s) (queue : QueueAt s q)
    (cap : q.buf.length ≤ capacity) :
    ∃ t, DepthPath 0 s t (if q.buf.length ≤ q.flight then 0xdd1 else 0xd28) ∧
      FlightAt t q ∧ Keep s t [0,2,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opd0a p.wide) 0xd10 7
    ((memLoad s.external Global.snd_nxt 32).setWidth 64)
    (pinnedd0a p.wide) ⟨p.ip,access.read (x := Global.snd_nxt) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opd10 p.wide) 0xd12 2
    ((dword a 7).setWidth 64) (pinnedd10 p.wide) pa.ip rfl rfl
  have ac := access.same pb.mem
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opd12 p.wide) 0xd18 2
    ((dword b 2 - memLoad b.external Global.snd_una 32).setWidth 64)
    (pinnedd12 p.wide) ⟨pb.ip,ac.read (x := Global.snd_una) (by decide)⟩ rfl rfl
  have ad := access.same pc.mem
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opd18 p.wide) 0xd1f 0
    (memLoad c.external Global.snd_len 64) (pinnedd18 p.wide)
    ⟨pc.ip,ad.read (x := Global.snd_len) (by decide)⟩ rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := opd1f p.wide) 0xd22
    (pinnedd1f p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := opd22 p.wide) 0xdd1 0xd28 6
    (pinnedd22 p.wide) pe.ip rfl rfl
  have seq : dword a 7 = q.nxt.toBitVec := by
    unfold dword
    rw [ga,queue.nxt]
    exact CoreTransfer.low32 _
  have used : (gpr d 2).toNat = q.flight := by
    have v : dword b 2 = q.nxt.toBitVec := by
      unfold dword
      rw [gb,seq]
      exact CoreTransfer.low32 _
    rw [gd,gc,pb.mem,v,queue.una]
    change ((q.nxt.toBitVec - q.una.toBitVec).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  have len : (gpr d 0).toNat = q.buf.length := by
    rw [gd,pc.mem,queue.len]
    change (BitVec.ofNat 64 q.buf.length).toNat = _
    unfold capacity at cap
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cmp : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 2) := sameFlags flags.flags
  rw [CoreTransfer.cond,condHolds_6,cmp,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,len,used] at pt
  refine ⟨t,by simpa only [decide_eq_true_eq] using pt,⟨?_,?_,?_⟩,?_⟩
  · unfold dword
    rw [gt,ge,gd,gc,gb]
    exact seq
  · rw [gt,ge,used]
  · rw [gt,ge,len]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  rw [gt,ge,gd,gc,gb,ga]
  simp only [setReg,hi.1,hi.2.1,hi.2.2,ite_false]

omit [DataModel σ] in
theorem pushBase (p : At s 0xd28) :
    ∃ t, DepthPath 0 s t 0xd35 ∧ gpr t 12 = Global.sndbuf ∧ gpr t 15 = 32768 ∧
      Keep s t [12,15] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opd28 p.wide) 0xd2e 15 32768
    (pinnedd28 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := opd2e p.wide) 0xd35 12 Global.sndbuf
    (pinnedd2e p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt]; rfl,by rw [gt,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [gt,ga,setReg,free.1,free.2,ite_false]

theorem pushWindow {peer : Peer} (p : At s 0xd35) (a : GlobalAccess s)
    (wnd : PeerAt s peer) (limit : gpr s 15 = 32768) (used : (gpr s 2).toNat = q.flight) :
    let room := min peer.peerWnd.toNat 32768
    ∃ t, DepthPath 0 s t (if room ≤ q.flight then 0xdd1 else 0xd4a) ∧
      (q.flight < room → (gpr t 1).toNat = room - q.flight) ∧ Keep s t [1] := by
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) p).edit (op := opd35 p.wide) 0xd3b 1
    ((memLoad s.external Global.peer_wnd 32).setWidth 64)
    (pinnedd35 p.wide) ⟨p.ip,a.read (x := Global.peer_wnd) (by decide)⟩ rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opd3b p.wide) 0xd3e
    (pinnedd3b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opd3e p.wide) 0xd42 1
    ((if cond c 3 then dword c 15 else dword c 1).setWidth 64)
    (pinnedd3e p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.editEffect (op := opd42 p.wide) 0xd44 1
    ((dword d 1 - dword d 2).setWidth 64) (pinnedd42 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := opd44 p.wide) 0xdd1 0xd4a 6
    (pinnedd44 p.wide) pe.ip rfl rfl
  have v : (dword b 1).toNat = peer.peerWnd.toNat := by
    unfold dword
    rw [gb,wnd.wnd]
    change (((peer.peerWnd.toBitVec.setWidth 32).setWidth 64).setWidth 32).toNat = _
    rw [CoreTransfer.low32,BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  have l : (dword b 15).toNat = 32768 := by
    unfold dword
    rw [gb]
    change ((gpr s 15).setWidth 32).toNat = _
    rw [limit]; rfl
  have flag : cond c 3 = !decide (peer.peerWnd.toNat < 32768) := by
    have eq : CoreTransfer.status c = cmpSpec (dword b 1) (dword b 15) := sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_3,eq,Refine.cmpSpec_CF,v,l]
  have room : (dword d 1).toNat = min peer.peerWnd.toNat 32768 := by
    have u : dword d 1 = if cond c 3 then dword b 15 else dword b 1 := by
      unfold dword
      rw [gd]
      change (((if cond c 3 then dword c 15 else dword c 1).setWidth 64).setWidth 32) = _
      rw [CoreTransfer.low32]
      unfold dword
      rw [gc]
    rw [u,flag]
    by_cases small : peer.peerWnd.toNat < 32768
    · rw [decide_eq_true small,Nat.min_eq_left (Nat.le_of_lt small)]
      exact v
    · rw [decide_eq_false small,Nat.min_eq_right (Nat.le_of_not_lt small)]
      exact l
  have flight : (dword d 2).toNat = q.flight := by
    have fit : q.flight < 2^32 := (q.nxt - q.una).toBitVec.isLt
    unfold dword
    rw [gd,gc,gb]
    change ((gpr s 2).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,used,Nat.mod_eq_of_lt fit]
  have cmp : CoreTransfer.status e = cmpSpec (dword d 1) (dword d 2) := sameFlags ee.flags
  rw [CoreTransfer.cond,condHolds_6,cmp,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,room,flight] at pt
  refine ⟨t,by simpa only [decide_eq_true_eq] using pt,?_,?_⟩
  · intro pos
    rw [gt,ge]
    change ((dword d 1 - dword d 2).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_sub_of_le
      (by change (dword d 2).toNat ≤ (dword d 1).toNat; rw [room,flight]; exact Nat.le_of_lt pos),room,flight]
  · intro j free
    simp only [List.mem_singleton] at free
    simp only [gt,ge,gd,gc,gb,setReg,free,ite_false]

omit [Bindings] in
private theorem minWord (x y : Word) :
    (if !decide (x.toNat < y.toNat) then y else x).toNat = min x.toNat y.toNat := by
  by_cases less : x.toNat < y.toNat
  · rw [decide_eq_true less,Nat.min_eq_left (Nat.le_of_lt less)]; rfl
  · rw [decide_eq_false less,Nat.min_eq_right (Nat.le_of_not_lt less)]; rfl

theorem pushMss {peer : Peer} (p : At s 0xd4a) (access : GlobalAccess s)
    (peerAt : PeerAt s peer) (len : (gpr s 0).toNat = q.buf.length)
    (used : (gpr s 2).toNat = q.flight)
    (room : (gpr s 1).toNat = min peer.peerWnd.toNat 32768 - q.flight)
    (live : q.flight < q.buf.length) (avail : q.flight < min peer.peerWnd.toNat 32768) :
    ∃ t, DepthPath 0 s t 0xd65 ∧ Keep s t [0,6,14] ∧
      (gpr t 14).toNat = q.count peer.peerMss peer.peerWnd ∧
      0 < q.count peer.peerMss peer.peerWnd := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opd4a p.wide) 0xd4d 0
    (gpr s 0 - gpr s 2) (pinnedd4a p.wide) p.ip rfl rfl
  have aa := access.same pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opd4d p.wide) 0xd54 6
    ((memLoad a.external Global.peer_mss 16).setWidth 64)
    (pinnedd4d p.wide) ⟨pa.ip,aa.read (x := Global.peer_mss) (by decide)⟩ rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opd54 p.wide) 0xd57
    (pinnedd54 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opd57 p.wide) 0xd5b 0
    (if cond c 3 then gpr c 6 else gpr c 0) (pinnedd57 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opd5b p.wide) 0xd5e
    (pinnedd5b p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := pe.editEffect (op := opd5e p.wide) 0xd61 14
    (gpr e 0) (pinnedd5e p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := opd61 p.wide) 0xd65 14
    (if cond f 3 then gpr f 1 else gpr f 14) (pinnedd61 p.wide) pf.ip rfl rfl
  have unsent : (gpr b 0).toNat = q.buf.length - q.flight := by
    rw [gb,ga]
    change (gpr s 0 - gpr s 2).toNat = _
    rw [BitVec.toNat_sub_of_le (by change (gpr s 2).toNat ≤ (gpr s 0).toNat; rw [len,used]; omega),len,used]
  have mss : (gpr b 6).toNat = peer.peerMss.toNat := by
    rw [gb,pa.mem,peerAt.mss]
    change (peer.peerMss.toBitVec.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]; rfl
  have first : (gpr d 0).toNat = min (q.buf.length - q.flight) peer.peerMss.toNat := by
    have flags : CoreTransfer.status c = cmpSpec (gpr b 0) (gpr b 6) := sameFlags ec.flags
    have value : gpr d 0 = if cond c 3 then gpr b 6 else gpr b 0 := by rw [gd,gc]; rfl
    rw [value,CoreTransfer.cond,condHolds_3,flags,Refine.cmpSpec_CF,minWord,unsent,mss]
  have second : (gpr t 14).toNat = min (gpr d 0).toNat (gpr d 1).toNat := by
    have flags : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 1) := sameFlags ee.flags
    have same : CoreTransfer.status f = CoreTransfer.status e :=
      ef.agrees.agree .flags (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
    have value : gpr t 14 = if cond f 3 then gpr d 1 else gpr d 0 := by
      rw [gt,gf,ge]; rfl
    rw [value,CoreTransfer.cond,condHolds_3,same,flags,Refine.cmpSpec_CF,minWord]
  have remaining : gpr d 1 = gpr s 1 := by rw [gd,gc,gb,ga]; rfl
  refine ⟨t,pt,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gf,ge,gd,gc,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]
  · rw [second,first,remaining,room,Queue.count,Nat.min_eq_left peerAt.bound]
    omega
  · have := peerAt.pos
    unfold Queue.count
    omega

omit [DataModel σ] in
theorem pushArgs (p : At s 0xd65) (seq : dword s 7 = q.nxt.toBitVec)
    (base : gpr s 12 = Global.sndbuf) (offset : (gpr s 2).toNat = q.flight)
    (count : (gpr s 14).toNat = q.count peer.peerMss peer.peerWnd) :
    ∃ t, DepthPath 0 s t 0xd70 ∧ Keep s t [1,2,6] ∧ PushRegs t q peer := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opd65 p.wide) 0xd68 2
    (gpr s 2 + gpr s 12) (pinnedd65 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opd68 p.wide) 0xd6d 6 24
    (pinnedd68 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := opd6d p.wide) 0xd70 1 (gpr b 14)
    (pinnedd6d p.wide) pb.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]
  · unfold dword; rw [gt,gb,ga]; exact seq
  · rw [gt,gb]; rfl
  · rw [gt,gb,ga]
    change gpr s 2 + gpr s 12 = _
    rw [base,BitVec.add_comm,bump,← offset,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [gt,gb,ga]; exact count

theorem pushDecision {peer : Peer} (p : At s 0xd35)
    (g : GlobalAccess s) (params : PeerAt s peer) (ready : PushReady s q) :
    (∃ t, DepthPath 0 s t 0xdd1 ∧ Keep s t [1]) ∨
    (∃ t, DepthPath 0 s t 0xd70 ∧ Keep s t [0,1,2,6,14] ∧
      PushRegs t q peer ∧ (gpr t 14).toNat = q.count peer.peerMss peer.peerWnd ∧
      0 < q.count peer.peerMss peer.peerWnd) := by
  obtain ⟨a,pa,room,ka⟩ := pushWindow (q := q) p g params ready.limit ready.used
  by_cases shut : min peer.peerWnd.toNat 32768 ≤ q.flight
  · rw [ite_eq_left shut] at pa
    exact .inl ⟨a,pa,ka⟩
  rw [ite_eq_right shut] at pa
  have avail := Nat.lt_of_not_le shut
  have len : (gpr a 0).toNat = q.buf.length := by rw [ka 0 (by decide),ready.len]
  have used : (gpr a 2).toNat = q.flight := by rw [ka 2 (by decide),ready.used]
  have ma : PeerAt a peer :=
    params.keep (Binary.Change.still (lo := 0) (hi := 0) pa.mem) (by decide)
  obtain ⟨b,pb,kb,count,positive⟩ := pushMss (q := q) pa.toAt (g.same pa.mem)
    ma len used (room avail) ready.live avail
  have seq : dword b 7 = q.nxt.toBitVec := by
    unfold dword
    rw [kb 7 (by decide),ka 7 (by decide)]
    exact ready.seq
  have ptr : gpr b 12 = Global.sndbuf := by rw [kb 12 (by decide),ka 12 (by decide),ready.base]
  have start : (gpr b 2).toNat = q.flight := by rw [kb 2 (by decide),used]
  obtain ⟨t,pt,kt,regs⟩ := pushArgs (peer := peer) pb.toAt seq ptr start count
  refine .inr ⟨t,(pa.join pb).join pt,?_,regs,by rw [kt 14 (by decide),count],positive⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([0,1,2,6,14] : List Reg) →
      i ∉ ([1,2,6] : List Reg) ∧ i ∉ ([0,6,14] : List Reg) ∧ i ∉ ([1] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := ok j free
  rw [kt j x,kb j y,ka j z]

theorem pushEnter [StackModel σ] [Separate σ]
    (p : Fr s 0xceb (n+25) vs) (g : GlobalAccess s) (socket : SocketAt s z)
    (online : z.phase = .online) (cap : z.q.buf.length ≤ capacity)
    (room : Launch.Machine.srcEnd + 200 ≤ (stackPtr s).toNat) :
    ∃ t, Track (stackPtr s).toNat s t ∧ Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat ∧
      (PushFrame s t 0xdd1 n vs ∨ (PushFrame s t 0xd35 n vs ∧ PushReady t z.q)) := by
  obtain ⟨a,ha⟩ := pushSaves (n := n+20) stablePush p (by omega)
  obtain ⟨b,pb,bx,kb⟩ := pushGuard ha.here (ha.delta.read (g.read (x := netState) (by decide)))
  have sp : stackPtr b = stackPtr a := kb 4 (by decide)
  have fb : PushFrame s b
      (if memLoad a.external netState 32 ≠ 2 ∧ memLoad a.external netState 32 ≠ 3
        then 0xdd1 else 0xd0a) n vs :=
    ⟨⟨pb.mapped,pb.wide,pb.ready,pb.ip,ha.frame.bank.same sp pb.mem⟩,
      by rw [sp]; exact ha.sp,(kb 13 (by decide)).trans (ha.keep 13 (by decide)),bx⟩
  have db := ha.delta.then (.still pb.mem)
  by_cases inactive : memLoad a.external netState 32 ≠ 2 ∧ memLoad a.external netState 32 ≠ 3
  · rw [ite_eq_left inactive] at fb
    exact ⟨b,ha.safe.join (Track.read (top := (stackPtr s).toNat) pb (by have := ha.sp; omega)),by rw [sp]; exact db,.inl fb⟩
  rw [ite_eq_right inactive] at fb
  have low := ha.frame.bank.free.low
  have sb := socket.keep cap db (.above (Nat.le_trans (by decide) low))
  obtain ⟨c,pc,fc,kc⟩ := pushFlight fb.here (g.keep db) (sb.queue online) cap
  have hc := fb.same (ordinaryPath pc) kc
  have sc : stackPtr c = stackPtr a := (show stackPtr c = stackPtr b from kc 4 (by decide)).trans sp
  have dc := db.then (.still pc.mem)
  have wc := ha.safe.join ((Track.read (top := (stackPtr s).toNat) pb (by have := ha.sp; omega)).join (Track.read (top := (stackPtr s).toNat) pc (by have := fb.sp; omega)))
  by_cases empty : z.q.buf.length ≤ z.q.flight
  · rw [ite_eq_left empty] at hc
    exact ⟨c,wc,by rw [sc]; exact dc,.inl hc⟩
  rw [ite_eq_right empty] at hc
  obtain ⟨t,pt,ptr,limit,kt⟩ := pushBase hc.here
  have st : stackPtr t = stackPtr a := (show stackPtr t = stackPtr c from kt 4 (by decide)).trans sc
  refine ⟨t,wc.join (Track.read (top := (stackPtr s).toNat) pt (by have := hc.sp; omega)),by rw [st]; exact dc.then (.still pt.mem),
    .inr ⟨hc.same (ordinaryPath pt) kt,⟨⟨?_,?_,?_⟩,ptr,limit,Nat.lt_of_not_le empty⟩⟩⟩
  · unfold dword; rw [kt 7 (by decide)]; exact fc.seq
  · rw [kt 2 (by decide),fc.used]
  · rw [kt 0 (by decide),fc.len]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
