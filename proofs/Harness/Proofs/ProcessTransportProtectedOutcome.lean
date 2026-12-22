import Harness.Proofs.ProcessTransportOutcome
import Harness.Proofs.HighMainClockDepthOps
import Harness.Proofs.ProcessTransportProtectedCheck

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root u : X86.State σ} {cfg : FilterConfig}
    {f : ByteArray} {i j n lo hi : Nat} {vs : List Word}

theorem sendExit [StackModel σ] (p : Fr s 0x736 n [])
    (upper : Upper s (stackPtr root - 48) (sendSlots root (pcAt j :: vs)))
    (depth : (stackPtr s).toNat + 88 = (stackPtr root).toNat)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (ordinary : ProtectedOffset j) :
    ∃ t, Fr t j 0 vs ∧ Track (stackPtr root).toNat s t ∧ Kept root t ∧
      stackPtr t = stackPtr root + 8 ∧ gpr t 0 = gpr s 0 ∧ t.external = s.external := by
  have h : At s 0x736 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga,step⟩ := (StablePath.start (top := 0) h).clockEdit (op := op736 p.wide) 0x73a 4
    (gpr s 4 + 40) (pinned736 p.wide) p.rip rfl rfl
  have sp : stackPtr a = stackPtr s + 40 := by change gpr a 4 = _; rw [ga]; rfl
  have high := p.bank.free.low
  have small := (stackPtr root).isLt
  have value : (stackPtr a).toNat = (stackPtr s).toNat + 40 := by
    rw [sp,BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  have saved : stackPtr a = stackPtr root - 48 := by
    apply BitVec.eq_of_toNat_eq
    rw [value,BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr root).toNat; omega)]
    change _ = (stackPtr root).toNat - 48
    omega
  have frame : Fr a 0x73a 0 (sendSlots root (pcAt j :: vs)) :=
    ⟨pa.mapped,p.wide,pa.ready,pa.ip,⟨by rw [Lower]; omega,by
      rw [saved]
      exact upper.move (.still (lo := 0) pa.mem) (Nat.zero_le _)⟩⟩
  obtain ⟨t,pt,cert,kept,st,res,same⟩ := sendRestore (root := root) frame limit safe ordinary
  have adjust : Track (stackPtr root).toNat s a :=
    ⟨pa.safe,pa.stable.mono (Nat.zero_le _),.one step (by omega)⟩
  refine ⟨t,pt,adjust.join (cert.mono (by omega)),kept,?_,by rw [res,ga]; rfl,same.trans pa.mem⟩
  rw [st,saved,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem leaveTx [StackModel σ] (q : TxFrame s t i n (pcAt j :: vs) f)
    (p : At u 0x736) (sp : stackPtr u = stackPtr t)
    (d : Binary.Change t u lo hi) (below : hi ≤ Binary.floor)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (ordinary : ProtectedOffset j) :
    ∃ v, Fr v j 0 vs ∧ Track (stackPtr s).toNat u v ∧ Kept s v ∧
      stackPtr v = stackPtr s + 8 ∧ gpr v 0 = gpr u 0 ∧ v.external = u.external := by
  have high := q.frame.bank.free.low
  have depth := q.sp
  have stack : Fr u 0x736 (n+8) [] :=
    ⟨p.mapped,p.wide,p.ready,p.ip,q.frame.bank.next sp d (by omega)⟩
  have frame := q.upper.move d (by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
    change _ ≤ (stackPtr s).toNat - 48
    omega)
  exact sendExit stack frame (by rw [sp]; exact depth) limit safe ordinary

section
variable [Separate σ]

theorem addBytes (p : At s 0x729) (w : CounterAccess s byteCounter)
    (len : DataReadable s (localAt (gpr s 5) 48) 8) :
    ∃ t, At t 0x734 ∧ FlatTrack 0x100060130 s t ∧ Keep s t [0] ∧
      Binary.Change s t byteCounter.toNat (byteCounter.toNat+8) ∧
      memLoad t.external byteCounter 64 = memLoad s.external byteCounter 64 +
        memLoad s.external (localAt (gpr s 5) 48) 64 := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op729 p.wide) 0x72d 0
    (memLoad s.external (localAt (gpr s 5) 48) 64) (pinned729 p.wide) ⟨p.ip,len⟩ rfl rfl
  have d : Binary.Change s a byteCounter.toNat (byteCounter.toNat+8) := .still pa.mem
  have wa := w.move d
  obtain ⟨t,pt,st⟩ := packetStore (op := op72d p.wide) pa.toAt 0x734 byteCounter
    (memLoad a.external byteCounter 64 + gpr a 0) wa.write (by decide)
    (pinned72d p.wide) ⟨pa.ip,wa.write,wa.rmw⟩ rfl rfl
  refine ⟨t,pt,(FlatTrack.read (top := 0x100060130) pa).join (FlatTrack.store st (st.stableNetwork (by decide) (by decide))),?_,d.then st.change,?_⟩
  · intro j ne
    simp only [List.mem_singleton] at ne
    rw [st.regs,ga]
    simp only [setReg,ne,ite_false]
  · rw [readBack st.toPutBlock (by decide) (by decide),pa.mem,ga]; rfl

theorem txCounted (p : At s 0x722) (frames : CounterAccess s txCounter)
    (bytes : CounterAccess s byteCounter) (len : DataReadable s (localAt (gpr s 5) 48) 8) :
    ∃ a t, PacketStore s a 0x729 txCounter (memLoad s.external txCounter 64 + 1) ∧
      At t 0x734 ∧ FlatTrack 0x100060130 a t ∧ Keep s t [0] ∧
      Binary.Change a t byteCounter.toNat (byteCounter.toNat+8) ∧
      memLoad t.external txCounter 64 = memLoad s.external txCounter 64 + 1 := by
  obtain ⟨a,pa,sa⟩ := incFrames p frames
  obtain ⟨t,pt,walk,kt,dt,_⟩ := addBytes pa (bytes.move sa.change)
    (by rw [sa.regs]; exact sa.change.read len)
  refine ⟨a,t,checkedStore sa (by rw [p.ip]; decide),pt,walk,fun j free => (kt j free).trans (congrFun sa.regs j),dt,?_⟩
  rw [loadBefore dt txCounter 64 (by decide) (by decide)]
  exact readBack (PacketStore.toPutBlock (zone := SiteScope.all) sa) (by decide) (by decide)

end

variable [StackModel σ]

theorem sendDeadline (p : At s 0x751) :
    ∃ t, DepthPath 0 s t 0x422 ∧ gpr t 0 = missedDeadline ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op751 p.wide) 0x758 0 missedDeadline
    (pinned751 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op758 p.wide) 0x422
    (pinned758 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j free
  rw [gt,ga,setReg,ite_eq_right (by simpa using free)]

theorem sendDenied (p : At s 0x716) :
    ∃ t, DepthPath 0 s t 0x422 ∧ gpr t 0 = refusedFrame ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op716 p.wide) 0x71d 0 refusedFrame
    (pinned716 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op71d p.wide) 0x422
    (pinned71d p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j free
  rw [gt,ga,setReg,ite_eq_right (by simpa using free)]

theorem sendError (p : At s 0x745) :
    ∃ t, DepthPath 0 s t 0x422 ∧ gpr t 0 = transmitFailed ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op745 p.wide) 0x74c 0 transmitFailed
    (pinned745 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op74c p.wide) 0x422
    (pinned74c p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j free
  rw [gt,ga,setReg,ite_eq_right (by simpa using free)]

variable [Separate σ]

theorem selectFailure (p : At s 0x709) (w : CounterAccess s denialCounter) :
    ∃ t, At t 0x422 ∧ FlatTrack 0x100060130 s t ∧ Keep s t [0] ∧
      gpr t 0 = (if gpr s 0 = -13 then refusedFrame else transmitFailed) ∧
      Binary.Change s t denialCounter.toNat (denialCounter.toNat+8) ∧
      memLoad t.external denialCounter 64 = memLoad s.external denialCounter 64 +
        (if gpr s 0 = -13 then 1 else 0) := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op709 p.wide) 0x70d
    (pinned709 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op70d p.wide) 0x745 0x70f 5
    (pinned70d p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (-13 : Word) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pb
  by_cases denied : gpr s 0 = -13
  · rw [beq_iff_eq.mpr denied] at pb
    have d : Binary.Change s b denialCounter.toNat (denialCounter.toNat+8) := .still pb.mem
    obtain ⟨c,pc,sc⟩ := incDenials pb.toAt (w.move d)
    obtain ⟨t,pt,v,k⟩ := sendDenied pc
    refine ⟨t,pt.toAt,(FlatTrack.read (top := 0x100060130) pb).join ((FlatTrack.store (checkedStore sc (by rw [pb.ip]; decide)) ((checkedStore sc (by rw [pb.ip]; decide)).stableNetwork (by decide) (by decide))).join (FlatTrack.read (top := 0x100060130) pt)),?_,by rw [ite_eq_left denied]; exact v,
      (d.then sc.change).then (.still pt.mem),?_⟩
    · intro j free
      rw [k j free,sc.regs,gb,ga]
    · rw [ite_eq_left denied,pt.mem,readBack (PacketStore.toPutBlock (zone := SiteScope.all) sc) (by decide) (by decide),pb.mem]
  · rw [show (gpr s 0 == (-13 : Word)) = false by simpa using denied] at pb
    obtain ⟨t,pt,v,k⟩ := sendError pb.toAt
    refine ⟨t,pt.toAt,(FlatTrack.read (top := 0x100060130) pb).join (FlatTrack.read (top := 0x100060130) pt),?_,by rw [ite_eq_right denied]; exact v,
      .still (pt.mem.trans pb.mem),by rw [ite_eq_right denied,pt.mem,pb.mem]; exact (BitVec.add_zero _).symm⟩
    intro j free
    rw [k j free,gb,ga]

theorem setFailure (p : At s 0x422)
    (err : DataWritable s errorWord 8) (state : DataWritable s netState 4) :
    ∃ a b t, PacketStore s a 0x429 errorWord (gpr s 0) ∧
      PacketStore a b 0x433 netState (4#32) ∧ DepthPath 0 b t 0x736 ∧
      Keep s t [0] ∧ gpr t 0 = 0xffffffff ∧
      memLoad t.external netState 32 = 4 ∧ memLoad t.external errorWord 64 = gpr s 0 := by
  obtain ⟨a,pa,sa⟩ := packetStore (op := op422 p.wide) p 0x429 errorWord (gpr s 0)
    err (by decide) (pinned422 p.wide) ⟨p.ip,err⟩ rfl rfl
  have w := sa.change.write state
  obtain ⟨b,pb,sb⟩ := packetStore (op := op429 p.wide) pa 0x433 netState (4#32)
    w (by decide) (pinned429 p.wide) ⟨pa.ip,w⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := (DepthPath.start (top := 0) pb).edit (op := op433 p.wide) 0x438 0 0xffffffff
    (pinned433 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pc.plain (op := op438 p.wide) 0x736
    (pinned438 p.wide) pc.ip rfl rfl
  refine ⟨a,b,t,sa,sb,pt,?_,by rw [gt,gc]; rfl,?_,?_⟩
  · intro j free
    rw [gt,gc,setReg,ite_eq_right (by simpa using free),sb.regs,sa.regs]
  · rw [pt.mem]
    exact readBack sb.toPutBlock (by decide) (by decide)
  · rw [pt.mem,loadBefore sb.change errorWord 64 (by decide) (by decide)]
    exact readBack sa.toPutBlock (by decide) (by decide)

theorem sentFrame (r : TxProgress s t cfg)
    (q : TxFrame s t 0x722 n (pcAt j :: vs) f)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (ordinary : ProtectedOffset j) :
    ∃ v, Track (stackPtr s).toNat t v ∧ SendResult s v j vs cfg true := by
  obtain ⟨a,b,sa,pb,wb,kb,db,tx⟩ := txCounted q.here (q.access.counter (by decide))
    (q.access.counter (by decide)) (q.room.access 48 8 (by decide) (by decide) (by decide)).2
  obtain ⟨u,pu,ku,val⟩ := txSuccess pb
  have diff : Binary.Change t u txCounter.toNat (byteCounter.toNat+8) :=
    ((sa.change.expand (Nat.le_refl _) (by decide)).then
      (db.expand (by decide) (Nat.le_refl _))).then (.still pu.mem)
  have sp : stackPtr u = stackPtr t := (ku 4 (by decide)).trans (kb 4 (by decide))
  obtain ⟨v,pv,wv,kept,top,ans,mem⟩ := leaveTx q pu.toAt sp diff (by decide) limit safe ordinary
  have d := diff.then (.still mem)
  have stable := SendStable.low d (by decide) (by decide)
  have run := (FlatTrack.store sa (sa.stableNetwork (by decide) (by decide))).join
    (wb.join (FlatTrack.read (top := 0x100060130) pu))
  have topSp := q.sp
  have low := q.frame.bank.free.low
  refine ⟨v,(run.bound (Nat.le_trans (by decide : 0x100060130 ≤ Binary.floor)
    (by omega)) (by omega)).join wv,
    r.toSendStable.join stable,pv,top,kept,r.writes.join (.region d q.high (by decide)),
    q.access.keep d,r.route.keep d (by decide),ans.trans val,?_,?_⟩
  · exact (loadBefore d Global.state 32 (by decide) (by decide)).trans r.state
  · change memLoad v.external txCounter 64 = memLoad s.external txCounter 64 + 1
    rw [mem,pu.mem,tx]
    exact congrArg (fun x : Word => x + 1) r.tx

private theorem toFailure (p : At t i) (access : GlobalAccess t)
    (site : i = 0x709 ∨ i = 0x751) :
    ∃ a, At a 0x422 ∧ FlatTrack 0x100060130 t a ∧ stackPtr a = stackPtr t ∧
      Binary.Change t a denialCounter.toNat (denialCounter.toNat+8) := by
  rcases site with rfl | rfl
  · obtain ⟨a,pa,wa,ka,_,da,_⟩ := selectFailure p (access.counter (by decide))
    exact ⟨a,pa,wa,ka 4 (by decide),da⟩
  · obtain ⟨a,pa,_,ka⟩ := sendDeadline p
    exact ⟨a,pa.toAt,(FlatTrack.read (top := 0x100060130) pa),ka 4 (by decide),.still pa.mem⟩

theorem failedFrame (r : TxProgress s t cfg)
    (q : TxFrame s t i n (pcAt j :: vs) f) (site : i = 0x709 ∨ i = 0x751)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (ordinary : ProtectedOffset j) :
    ∃ v, Track (stackPtr s).toNat t v ∧ SendResult s v j vs cfg false := by
  obtain ⟨a,pa,wa,spa,da⟩ := toFailure q.here q.access site
  have ga := q.access.keep da
  obtain ⟨b,c,u,sb,sc,pu,ku,val,dead,_⟩ := setFailure pa (ga.write (by decide)) (ga.write (by decide))
  have diff : Binary.Change t u errorWord.toNat (denialCounter.toNat+8) :=
    (((da.expand (by decide) (Nat.le_refl _)).then
      (sb.change.expand (Nat.le_refl _) (by decide))).then
      (sc.change.expand (by decide) (by decide))).then (.still pu.mem)
  have sp : stackPtr u = stackPtr t := (ku 4 (by decide)).trans spa
  obtain ⟨v,pv,wv,kept,top,ans,mem⟩ := leaveTx q pu.toAt sp diff (by decide) limit safe ordinary
  have dc := (sc.change.then (.still pu.mem)).then (.still mem)
  have same := ((SendStable.low da (by decide) (by decide)).join
    (.low sb.change (by decide) (by decide))).join (.low dc (by decide) (by decide))
  have writes : SendWrites t v (stackPtr s).toNat 152 :=
    ((SendWrites.region da q.high (by decide)).join
      (.region sb.change q.high (by decide))).join (.region dc q.high (by decide))
  have route := ((r.route.keep da (by decide)).afterError sb.change (by decide)).keep dc (by decide)
  have run := wa.join ((FlatTrack.store sb (sb.stableBeforeTables (by decide))).join
    ((FlatTrack.store sc (sc.stableNetwork (by decide) (by decide))).join
      (FlatTrack.read (top := 0x100060130) pu)))
  have topSp := q.sp
  have low := q.frame.bank.free.low
  refine ⟨v,(run.bound (Nat.le_trans (by decide : 0x100060130 ≤ Binary.floor)
    (by omega)) (by omega)).join wv,
    r.toSendStable.join same,pv,top,kept,r.writes.join writes,
    q.access.keep (diff.then (.still mem)),route,ans.trans val,?_,?_⟩
  · rw [mem]; exact dead
  · change memLoad v.external txCounter 64 = memLoad s.external txCounter 64
    rw [Http.Cpu.loadAbove dc txCounter 64 (by decide) (by decide),
      Http.Cpu.loadAbove sb.change txCounter 64 (by decide) (by decide),
      loadBefore da txCounter 64 (by decide) (by decide)]
    exact r.tx

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
