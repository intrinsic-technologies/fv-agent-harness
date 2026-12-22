import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollWindow
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}

omit [Bindings] in
private theorem narrow (x : BitVec 16) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem updateWindow (p : At s 0x9c8) (access : GlobalAccess s) (packet : PacketAt s) :
    ∃ t, At t 0x9d9 ∧ PollWalk 0x100060130 s t ∧ Keep s t [0] ∧
      Binary.Change s t peer_wnd.toNat (peer_wnd.toNat+4) ∧
      ∃ win : UInt16, memLoad t.external peer_wnd 32 = win.toBitVec.setWidth 32 := by
  have h : Payload (gpr s 6) (gpr s 13) (gpr s 15) := packet
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op9c8 p.wide) 0x9cc 0 _
    (pinned9c8 p.wide) ⟨p.ip,h.field access 14 2 (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op9cc p.wide) 0x9d0 0 _
    (pinned9cc p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op9d0 p.wide) 0x9d3 0
    (((gpr b 0).setWidth 16).setWidth 64) (pinned9d0 p.wide) pb.ip rfl rfl
  have slot : DataWritable c peer_wnd 4 := (access.same pc.mem).write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := op9d3 p.wide) pc.toAt 0x9d9 peer_wnd
    (dword c 0) slot (by decide) (pinned9d3 p.wide) ⟨pc.ip,slot⟩ rfl rfl
  refine ⟨t,pt,pc.pollNet.join (w.pollNetwork (by decide) (by decide)),?_,(Binary.Change.still pc.mem).then w.change,
    UInt16.ofBitVec ((gpr b 0).setWidth 16),?_⟩
  · intro j free
    have ne : j ≠ 0 := by simpa using free
    rw [w.regs,gc,gb,ga]
    simp only [setReg,ne,ite_false]
  · rw [readBack w.toPutBlock (by decide) (by decide),dword,gc]
    exact narrow ((gpr b 0).setWidth 16)

theorem install [StackModel σ] (p : At s 0x974) (access : GlobalAccess s) (packet : PacketAt s) :
    ∃ t, PollWalk 0x100060130 s t ∧ Installed s t := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op974 p.wide) 0x977 8 _
    (pinned974 p.wide) p.ip rfl rfl
  have rx : DataWritable a rcv_nxt 4 := (access.same pa.mem).write (by decide)
  obtain ⟨b,pb,wb⟩ := packetStore (op := op977 p.wide) pa.toAt 0x97e rcv_nxt
    (dword a 8) rx (by decide) (pinned977 p.wide) ⟨pa.ip,rx⟩ rfl rfl
  have db := (Binary.Change.still pa.mem).then wb.change
  have nx : DataWritable b snd_nxt 4 := (access.keep db).write (by decide)
  obtain ⟨c,pc,wc⟩ := packetStore (op := op97e p.wide) pb 0x984 snd_nxt
    (dword b 7) nx (by decide) (pinned97e p.wide) ⟨pb.ip,nx⟩ rfl rfl
  have kc : Keep s c [8] := by
    intro j free
    rw [wc.regs,wb.regs,ga,setReg,ite_eq_right (by simpa using free)]
  have h : Payload (gpr c 6) (gpr c 13) (gpr c 15) := packet.keep kc
  have ac := (access.keep db).keep wc.change
  obtain ⟨d,pd,gd⟩ := (StablePath.start (top := 0) pc).edit (op := op984 p.wide) 0x988 0 _
    (pinned984 p.wide) ⟨pc.ip,h.field ac 14 2 (by decide)⟩ rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op988 p.wide) 0x98c 0 _
    (pinned988 p.wide) pd.ip rfl rfl
  have ua : DataWritable e snd_una 4 := (ac.same pe.mem).write (by decide)
  obtain ⟨f,pf,wf⟩ := packetStore (op := op98c p.wide) pe.toAt 0x992 snd_una
    (dword e 7) ua (by decide) (pinned98c p.wide) ⟨pe.ip,ua⟩ rfl rfl
  obtain ⟨g,pg,gg⟩ := (StablePath.start (top := 0) pf).edit (op := op992 p.wide) 0x995 0
    (((gpr f 0).setWidth 16).setWidth 64) (pinned992 p.wide) pf.ip rfl rfl
  have ag := ((ac.same pe.mem).keep wf.change).same pg.mem
  have wn : DataWritable g peer_wnd 4 := ag.write (by decide)
  obtain ⟨i,pi,wi⟩ := packetStore (op := op995 p.wide) pg.toAt 0x99b peer_wnd
    (dword g 0) wn (by decide) (pinned995 p.wide) ⟨pg.ip,wn⟩ rfl rfl
  have st : DataWritable i Global.state 4 := (ag.keep wi.change).write (by decide)
  obtain ⟨j,pj,wj⟩ := packetStore (op := op99b p.wide) pi 0x9a5 Global.state
    (2#32) st (by decide) (pinned99b p.wide) ⟨pi.ip,st⟩ rfl rfl
  obtain ⟨t,pt,gt,_⟩ := (StablePath.start (top := 0) pj).plain (op := op9a5 p.wide) 0xaa1
    (pinned9a5 p.wide) pj.ip rfl rfl
  have cf := (Binary.Change.still pe.mem).then wf.change
  have fi := (Binary.Change.still pg.mem).then wi.change
  have it := wj.change.then (.still pt.mem)
  have throughC := ((pa.pollNet.join (wb.pollNetwork (by decide) (by decide))).join (wc.pollNetwork (by decide) (by decide)))
  have throughG := (((throughC.join pe.pollNet).join (wf.pollNetwork (by decide) (by decide))).join pg.pollNet)
  have path := (((throughG.join (wi.pollNetwork (by decide) (by decide))).join (wj.pollNetwork (by decide) (by decide))).join pt.pollNet)
  refine ⟨t,path,pt.toAt,CleanProtectedWalk.forgetWalk path.walk,
    ?_,⟨b,db,?_⟩,?_,?_,⟨UInt16.ofBitVec ((gpr f 0).setWidth 16),?_⟩,?_⟩
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,wj.regs,wi.regs,gg,wf.regs,ge,gd]
    simp only [setReg,free.1,ite_false]
    exact kc r (by simpa using free.2)
  · exact (wc.change.expand (by decide) (by decide)).then
      ((cf.expand (by decide) (by decide)).then
      ((fi.expand (by decide) (by decide)).then (it.expand (by decide) (by decide))))
  · rw [loadAcross (x := snd_nxt) (bits := 32) it (by decide) (by decide),
      loadAcross (x := snd_nxt) (bits := 32) fi (by decide) (by decide),
      loadAcross (x := snd_nxt) (bits := 32) cf (by decide) (by decide),readBack wc.toPutBlock (by decide) (by decide),
      dword,wb.regs,ga]
    rfl
  · rw [loadAcross (x := snd_una) (bits := 32) it (by decide) (by decide),
      loadAcross (x := snd_una) (bits := 32) fi (by decide) (by decide),
      readBack wf.toPutBlock (by decide) (by decide),dword,ge,gd]
    exact congrArg (BitVec.setWidth 32) (kc 7 (by decide))
  · rw [loadAcross (x := peer_wnd) (bits := 32) it (by decide) (by decide),readBack wi.toPutBlock (by decide) (by decide),
      dword,gg]
    exact narrow ((gpr f 0).setWidth 16)
  · rw [pt.mem,readBack wj.toPutBlock (by decide) (by decide)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
