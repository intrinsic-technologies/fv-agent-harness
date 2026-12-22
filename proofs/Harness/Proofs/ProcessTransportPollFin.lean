import Harness.Proofs.ProcessTransportPollSpill
import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {n : Nat} {vs : List Word}

theorem finGuard (h : Here root s 0xa6f n vs) (access : GlobalAccess s) :
    ∃ t, (CertPath s t 0xa9b ∨ CertPath s t 0xa7e ∧
      memLoad s.external Global.state 32 = 2) ∧ gpr t = gpr s := by
  obtain ⟨x,y,z,f⟩ := h.frame
  have p : At s 0xa6f := ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have flag : DataReadable s (gpr s 5 + 0xffffffffffffffd4) 1 := by
    rw [h.scratch.2.2]
    exact (access.part (i := 4) (k := 1) h.pairSlot (by decide)).1
  obtain ⟨a,pa,ga,_⟩ := (CertPath.start p).plain (op := opa6f p.wide) 0xa73
    (pinneda6f p.wide) ⟨p.ip,flag⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := opa73 p.wide) 0xa9b 0xa75 4
    (pinneda73 p.wide) pa.ip rfl rfl
  split at pb
  · exact ⟨b,.inl pb,gb.trans ga⟩
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opa75 p.wide) 0xa7c
    (pinneda75 p.wide) ⟨pb.ip,(access.same pb.mem).read (x := Global.state) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := opa7c p.wide) 0xa9b 0xa7e 5
    (pinneda7c p.wide) pc.ip rfl rfl
  have check : CoreTransfer.status c = cmpSpec (memLoad b.external Global.state 32) 2 :=
    sameFlags ec.flags
  rw [CoreTransfer.cond,condHolds_5,check,cmpSpec_ZF,pb.mem] at pt
  refine ⟨t,?_,gt.trans (gc.trans (gb.trans ga))⟩
  by_cases live : memLoad s.external Global.state 32 = 2
  · rw [live,beq_self_eq_true] at pt
    exact .inr ⟨pt,live⟩
  · rw [beq_eq_false_iff_ne.mpr live] at pt
    exact .inl pt

structure FinPath (s t : X86.State σ) : Prop extends At t 0xa9b where
  walk : CertWalk s t
  keep : Keep s t [11]
  stores : ∃ a, Binary.Change s a rcv_nxt.toNat (rcv_nxt.toNat+4) ∧
    Binary.Change a t Global.state.toNat (Global.state.toNat+4)
  state : memLoad t.external Global.state 32 = memLoad s.external Global.state 32 ∨
    memLoad s.external Global.state 32 = 2 ∧ memLoad t.external Global.state 32 = 3

theorem handleFin [Separate σ] [StackModel σ] (h : Here root s 0xa6f n vs)
    (access : GlobalAccess s) : ∃ t, FinPath s t := by
  obtain ⟨a,route,ga⟩ := finGuard h access
  rcases route with skip | ⟨pa,live⟩
  · exact ⟨a,skip.toAt,skip.walk,fun j _ => congrFun ga j,
      ⟨s,.still rfl,.still skip.mem⟩,.inl (by rw [skip.mem])⟩
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opa7e pa.wide) 0xa81 11 _
    (pinneda7e pa.wide) pa.ip rfl rfl
  have nxt : DataWritable b rcv_nxt 4 := (access.same pb.mem).write (by decide)
  obtain ⟨c,pc,wc⟩ := packetStore (op := opa81 pa.wide) pb.toAt 0xa88 rcv_nxt (dword b 11)
    nxt (by decide) (pinneda81 pa.wide) ⟨pb.ip,nxt⟩ rfl rfl
  have dc := (Binary.Change.still pb.mem).then wc.change
  have st : DataWritable c Global.state 4 := (access.keep dc).write (by decide)
  obtain ⟨d,pd,wd⟩ := packetStore (op := opa88 pa.wide) pc 0xa92 Global.state (3#32)
    st (by decide) (pinneda88 pa.wide) ⟨pc.ip,st⟩ rfl rfl
  obtain ⟨t,pt,gt,_⟩ := (CertPath.start pd).plain (op := opa92 pa.wide) 0xa9b
    (pinneda92 pa.wide) pd.ip rfl rfl
  refine ⟨t,pt.toAt,pb.walk.join (.cons wc.cert (.cons wd.cert pt.walk)),?_,
    ⟨c,dc,wd.change.then (.still pt.mem)⟩,.inr ⟨live,?_⟩⟩
  · intro r ne
    rw [gt,wd.regs,wc.regs,gb,ga,setReg,ite_eq_right (by simpa using ne)]
  · rw [pt.mem,readBack wd.toPutBlock (by decide) (by decide)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
