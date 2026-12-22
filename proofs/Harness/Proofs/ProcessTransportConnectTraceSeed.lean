import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceReturn
import Harness.Proofs.ProcessTransportConnectSeed

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame

variable {s t u a b : Slot.CPU} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

theorem protectedResetState (p : At s 0x2ff) (r : ResetAccess s) (zero : gpr s 14 = 0) :
    ∃ t, ProtectedWalk s t ∧ ResetResult s t := by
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
  have path := sa.network (by decide) (by decide)
  have path := path.join (sb.network (by decide) (by decide))
  have path := path.join (sc.network (by decide) (by decide))
  have path := path.join (sd.network (by decide) (by decide))
  have path := path.join (se.beforeTables (by decide))
  have path := path.join (sf.network (by decide) (by decide))
  have path := path.join (sg.network (by decide) (by decide))
  have path := path.join (sh.network (by decide) (by decide))
  have path := path.join (si.network (by decide) (by decide))
  have path := path.join (sj.network (by decide) (by decide))
  have path := path.join (st.network (by decide) (by decide))
  refine ⟨t,path,CleanProtectedWalk.forgetWalk path.walk,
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

theorem protectedSelectPort (p : At s 0x2cf) (rd : DataReadable s (gpr s 5 + (-30#64)) 2) :
    ∃ t, ProtectedPath s t 0x2f3 ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2cf p.wide) 0x2d3 0
    ((memLoad s.external (gpr s 5 + (-30#64)) 16).setWidth 64)
    (pinned2cf p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2d3 p.wide) 0x2d7 0
    (mergeGPR 16 (((gpr a 0).setWidth 16).rotateLeft 8) (gpr a 0))
    (pinned2d3 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2d7 p.wide) 0x2da 1
    (((gpr b 0).setWidth 16).setWidth 64) (pinned2d7 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op2da p.wide) 0x2dd 1
    ((dword c 1 >>> 7).setWidth 64) (pinned2da p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op2dd p.wide) 0x2e3 1
    ((BitVec.ofInt 32 ((dword d 1).toInt * (525#32).toInt)).setWidth 64)
    (pinned2dd p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op2e3 p.wide) 0x2e6 1
    ((dword e 1 >>> 16).setWidth 64) (pinned2e3 p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op2e6 p.wide) 0x2ec 1
    ((BitVec.ofInt 32 ((dword f 1).toInt * (16000#32).toInt)).setWidth 64)
    (pinned2e6 p.wide) pf.ip rfl rfl
  obtain ⟨h,ph,gh⟩ := pg.edit (op := op2ec p.wide) 0x2ee 0
    ((dword g 0 - dword g 1).setWidth 64) (pinned2ec p.wide) pg.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := ph.edit (op := op2ee p.wide) 0x2f3 0
    ((dword h 0 ||| 0xc000).setWidth 64) (pinned2ee p.wide) ph.ip rfl rfl
  refine ⟨t,pt,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gh,gg,gf,ge,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

theorem protectedReadSequence (p : At s 0x2fa) (rd : DataReadable s (gpr s 5 + (-28#64)) 4) :
    ∃ t, ProtectedPath s t 0x2ff ∧ Keep s t [0] ∧
      dword t 0 = bswapSpec (memLoad s.external (gpr s 5 + (-28#64)) 32) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2fa p.wide) 0x2fd 0
    ((memLoad s.external (gpr s 5 + (-28#64)) 32).setWidth 64)
    (pinned2fa p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op2fd p.wide) 0x2ff 0
    ((bswapSpec (dword a 0)).setWidth 64) (pinned2fd p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    simp only [List.mem_singleton] at free
    rw [gt]
    simp only [setReg,free,ite_false,ga]
  · unfold dword
    rw [gt]
    simp [setReg,dword,ga]

theorem protectedInitConnection (p : At s 0x2cf) (a : ResetAccess s) (zero : gpr s 14 = 0)
    (port : DataWritable s 0x10002f298 2) (r0 : DataReadable s (gpr s 5 + (-30#64)) 2)
    (r2 : DataReadable s (gpr s 5 + (-28#64)) 4)
    (above : 0x10002f29a ≤ (gpr s 5 + (-28#64)).toNat) :
    ∃ t, ProtectedWalk s t ∧ SeedResult s t := by
  obtain ⟨b,pb,kb⟩ := protectedSelectPort p r0
  have w := port.of_external_eq pb.mem
  obtain ⟨c,pc,sc⟩ := packetStore pb.toAt (op := op2f3 p.wide) 0x2fa 0x10002f298
    ((gpr b 0).setWidth 16) w (by decide) (pinned2f3 p.wide) ⟨pb.ip,w⟩ rfl rfl
  have ch : Binary.Change s c 0x10002f298 0x10002f29a :=
    (Binary.Change.still pb.mem).then sc.change
  have bp : gpr c 5 = gpr s 5 := by rw [sc.regs,kb 5 (by decide)]
  obtain ⟨d,pd,kd,seq⟩ := protectedReadSequence pc (by rw [bp]; exact ch.read r2)
  have cd := ch.then (.still pd.mem)
  have keep : Keep s d [0,1] := by
    intro j free
    rw [kd j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free; simpa only [List.mem_singleton] using free.1),sc.regs,kb j free]
  obtain ⟨t,tail,ht⟩ := protectedResetState pd.toAt (a.move cd) ((keep 14 (by decide)).trans zero)
  obtain ⟨u,v,low,mid,high⟩ := ht.stores
  have lim := Nat.le_trans r2.low MemoryLayout.limit_le
  rw [bp,loadAbove ch _ _ above lim] at seq
  have path := pb.safe.join ((sc.network (by decide) (by decide)).join (pd.safe.join tail))
  refine ⟨t,path,CleanProtectedWalk.forgetWalk path.walk,ht.here,
    ?_,⟨u,v,(cd.expand (by decide) (by decide)).then (low.expand (by decide) (by decide)),mid,high⟩,?_⟩
  · intro j free
    rw [ht.regs,keep j free]
  · rw [← seq]; exact ht.reset

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
