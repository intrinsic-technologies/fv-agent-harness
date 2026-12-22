import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ServiceElfClockAsk
import Harness.Proofs.ServiceHttpBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ} {x : Word} {ra : Word}

structure ResetAccess (s : X86.State σ) : Prop where
  iss : DataWritable s 0x10002f29c 4
  sndLen : DataWritable s 0x10002f2a0 8
  rcvLen : DataWritable s 0x10002f2a8 8
  rcvHead : DataWritable s 0x10002f2b0 8
  peerMss : DataWritable s 0x10002e008 2
  peerWnd : DataWritable s 0x10002f2b8 4
  sndNxt : DataWritable s 0x10002f2bc 4
  sndUna : DataWritable s 0x10002f2c0 4
  state : DataWritable s 0x10002f2c4 4
  retries : DataWritable s 0x10002f2c8 4
  rto : DataWritable s 0x10002f2d0 8

omit [Separate σ] in
theorem ResetAccess.move {lo hi : Nat} (a : ResetAccess s) (ch : Binary.Change s t lo hi) :
    ResetAccess t :=
  ⟨ch.write a.iss,ch.write a.sndLen,ch.write a.rcvLen,
    ch.write a.rcvHead,ch.write a.peerMss,ch.write a.peerWnd,
    ch.write a.sndNxt,ch.write a.sndUna,ch.write a.state,
    ch.write a.retries,ch.write a.rto⟩

structure ResetState (s : X86.State σ) (seq : BitVec 32) : Prop where
  iss : memLoad s.external 0x10002f29c 32 = seq
  sndLen : memLoad s.external 0x10002f2a0 64 = 0
  rcvLen : memLoad s.external 0x10002f2a8 64 = 0
  rcvHead : memLoad s.external 0x10002f2b0 64 = 0
  peerMss : memLoad s.external 0x10002e008 16 = 536
  peerWnd : memLoad s.external 0x10002f2b8 32 = 0
  sndNxt : memLoad s.external 0x10002f2bc 32 = seq
  sndUna : memLoad s.external 0x10002f2c0 32 = seq
  state : memLoad s.external 0x10002f2c4 32 = 1
  retries : memLoad s.external 0x10002f2c8 32 = 0
  rto : memLoad s.external 0x10002f2d0 64 = 200000000

structure ResetResult (s t : X86.State σ) : Prop where
  path : CertWalk s t
  here : At t 0x352
  regs : gpr t = gpr s
  stores : ∃ u v, Binary.Change s u 0x10002f29c 0x10002f2b8 ∧
    Binary.Change u v 0x10002e008 0x10002e00a ∧
    Binary.Change v t 0x10002f2b8 0x10002f2d8
  reset : ResetState t (dword s 0)

theorem resetState (p : At s 0x2ff) (r : ResetAccess s) (zero : gpr s 14 = 0) :
    ∃ t, ResetResult s t := by
  obtain ⟨a,pa,sa⟩ := packetStore p (op := op2ff p.wide) 0x305 0x10002f29c (dword s 0)
    r.iss (by decide) (pinned2ff p.wide) ⟨p.ip,r.iss⟩ rfl rfl
  have ra := r.move sa.change
  have ga := sa.regs
  obtain ⟨b,pb,sb⟩ := packetStore pa (op := op305 p.wide) 0x30c 0x10002f2a0 (gpr a 14)
    ra.sndLen (by decide) (pinned305 p.wide) ⟨pa.ip,ra.sndLen⟩ rfl rfl
  have rb := ra.move sb.change
  have gb := sb.regs.trans ga
  obtain ⟨c,pc,sc⟩ := packetStore pb (op := op30c p.wide) 0x313 0x10002f2a8 (gpr b 14)
    rb.rcvLen (by decide) (pinned30c p.wide) ⟨pb.ip,rb.rcvLen⟩ rfl rfl
  have rc := rb.move sc.change
  have gc := sc.regs.trans gb
  obtain ⟨d,pd,sd⟩ := packetStore pc (op := op313 p.wide) 0x31a 0x10002f2b0 (gpr c 14)
    rc.rcvHead (by decide) (pinned313 p.wide) ⟨pc.ip,rc.rcvHead⟩ rfl rfl
  have rd := rc.move sd.change
  have gd := sd.regs.trans gc
  obtain ⟨e,pe,se⟩ := packetStore pd (op := op31a p.wide) 0x323 0x10002e008 (536#16)
    rd.peerMss (by decide) (pinned31a p.wide) ⟨pd.ip,rd.peerMss⟩ rfl rfl
  have re := rd.move se.change
  have ge := se.regs.trans gd
  obtain ⟨f,pf,sf⟩ := packetStore pe (op := op323 p.wide) 0x32a 0x10002f2b8 (dword e 14)
    re.peerWnd (by decide) (pinned323 p.wide) ⟨pe.ip,re.peerWnd⟩ rfl rfl
  have rf := re.move sf.change
  have gf := sf.regs.trans ge
  obtain ⟨g,pg,sg⟩ := packetStore pf (op := op32a p.wide) 0x330 0x10002f2bc (dword f 0)
    rf.sndNxt (by decide) (pinned32a p.wide) ⟨pf.ip,rf.sndNxt⟩ rfl rfl
  have rg := rf.move sg.change
  have gg := sg.regs.trans gf
  obtain ⟨h,ph,sh⟩ := packetStore pg (op := op330 p.wide) 0x336 0x10002f2c0 (dword g 0)
    rg.sndUna (by decide) (pinned330 p.wide) ⟨pg.ip,rg.sndUna⟩ rfl rfl
  have rh := rg.move sh.change
  have gh := sh.regs.trans gg
  obtain ⟨i,pi,si⟩ := packetStore ph (op := op336 p.wide) 0x340 0x10002f2c4 (1#32)
    rh.state (by decide) (pinned336 p.wide) ⟨ph.ip,rh.state⟩ rfl rfl
  have ri := rh.move si.change
  have gi := si.regs.trans gh
  obtain ⟨j,pj,sj⟩ := packetStore pi (op := op340 p.wide) 0x347 0x10002f2c8 (dword i 14)
    ri.retries (by decide) (pinned340 p.wide) ⟨pi.ip,ri.retries⟩ rfl rfl
  have rj := ri.move sj.change
  have gj := sj.regs.trans gi
  obtain ⟨t,pt,st⟩ := packetStore pj (op := op347 p.wide) 0x352 0x10002f2d0 (200000000#64)
    rj.rto (by decide) (pinned347 p.wide) ⟨pj.ip,rj.rto⟩ rfl rfl
  have gt := st.regs.trans gj
  have dc : Binary.Change c d 0x10002f2b0 0x10002f2b8 :=
    sd.change
  have db : Binary.Change b d 0x10002f2a8 0x10002f2b8 :=
    (sc.change.expand (by decide) (by decide)).then (dc.expand (by decide) (by decide))
  have da : Binary.Change a d 0x10002f2a0 0x10002f2b8 :=
    (sb.change.expand (by decide) (by decide)).then (db.expand (by decide) (by decide))
  have ds : Binary.Change s d 0x10002f29c 0x10002f2b8 :=
    (sa.change.expand (by decide) (by decide)).then (da.expand (by decide) (by decide))
  have dj : Binary.Change j t 0x10002f2d0 0x10002f2d8 :=
    st.change
  have di : Binary.Change i t 0x10002f2c8 0x10002f2d8 :=
    (sj.change.expand (by decide) (by decide)).then (dj.expand (by decide) (by decide))
  have dh : Binary.Change h t 0x10002f2c4 0x10002f2d8 :=
    (si.change.expand (by decide) (by decide)).then (di.expand (by decide) (by decide))
  have dg : Binary.Change g t 0x10002f2c0 0x10002f2d8 :=
    (sh.change.expand (by decide) (by decide)).then (dh.expand (by decide) (by decide))
  have df : Binary.Change f t 0x10002f2bc 0x10002f2d8 :=
    (sg.change.expand (by decide) (by decide)).then (dg.expand (by decide) (by decide))
  have de : Binary.Change e t 0x10002f2b8 0x10002f2d8 :=
    (sf.change.expand (by decide) (by decide)).then (df.expand (by decide) (by decide))
  refine ⟨t,(CertWalk.one sa.cert).join ((CertWalk.one sb.cert).join ((CertWalk.one sc.cert).join (
    (CertWalk.one sd.cert).join ((CertWalk.one se.cert).join ((CertWalk.one sf.cert).join (
    (CertWalk.one sg.cert).join ((CertWalk.one sh.cert).join ((CertWalk.one si.cert).join (
    (CertWalk.one sj.cert).join ((CertWalk.one st.cert))))))))))),
    pt,gt,⟨d,e,ds,se.change,de⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [loadBefore de _ _ (by decide) (by decide),
      loadAbove se.change _ _ (by decide) (by decide),
      loadBefore da _ _ (by decide) (by decide),
      readBack sa.toPutBlock rfl (by decide)]
  · rw [loadBefore de _ _ (by decide) (by decide),
      loadAbove se.change _ _ (by decide) (by decide),
      loadBefore db _ _ (by decide) (by decide),
      readBack sb.toPutBlock rfl (by decide),
      ga,
      zero]
  · rw [loadBefore de _ _ (by decide) (by decide),
      loadAbove se.change _ _ (by decide) (by decide),
      loadBefore dc _ _ (by decide) (by decide),
      readBack sc.toPutBlock rfl (by decide),
      gb,
      zero]
  · rw [loadBefore de _ _ (by decide) (by decide),
      loadAbove se.change _ _ (by decide) (by decide),
      readBack sd.toPutBlock rfl (by decide),
      gc,
      zero]
  · rw [loadBefore de _ _ (by decide) (by decide),
      readBack se.toPutBlock rfl (by decide)]; rfl
  · rw [loadBefore df _ _ (by decide) (by decide),
      readBack sf.toPutBlock rfl (by decide),
      dword,
      ge,
      zero]; rfl
  · rw [loadBefore dg _ _ (by decide) (by decide),
      readBack sg.toPutBlock rfl (by decide),
      dword,
      gf]; rfl
  · rw [loadBefore dh _ _ (by decide) (by decide),
      readBack sh.toPutBlock rfl (by decide),
      dword,
      gg]; rfl
  · rw [loadBefore di _ _ (by decide) (by decide),
      readBack si.toPutBlock rfl (by decide)]; rfl
  · rw [loadBefore dj _ _ (by decide) (by decide),
      readBack sj.toPutBlock rfl (by decide),
      dword,
      gi,
      zero]; rfl
  · rw [readBack st.toPutBlock rfl (by decide)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
