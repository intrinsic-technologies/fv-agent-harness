import Harness.Proofs.ProcessTransportPushIdle
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCertStore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {q : Queue}

structure PushCursors (s : X86.State σ) (q : Queue) : Prop where
  nxt : dword s 1 = q.nxt.toBitVec
  una : dword s 0 = q.una.toBitVec

theorem pushTimer (p : At s 0xd79) (a : GlobalAccess s) (queue : QueueAt s q) :
    ∃ t, CertPath s t (if q.nxt.toBitVec = q.una.toBitVec then 0xd89 else 0xda8) ∧
      PushCursors t q ∧ Keep s t [0,1] := by
  obtain ⟨b,pb,gb⟩ := (CertPath.start p).edit (op := opd79 p.wide) 0xd7f 1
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
    ∃ t, At t 0xda8 ∧ CertWalk s t ∧ PushCursors t q ∧ Keep s t [0,1] ∧
      Binary.Change s t Global.rto_deadline.toNat (Global.rto_deadline.toNat+8) ∧
      memLoad t.external Global.rto_deadline 64 =
        gpr s 0 + memLoad s.external Global.rto_ns 64 := by
  obtain ⟨b,pb,gb⟩ := (CertPath.start p).edit (op := opd8e p.wide) 0xd95 0
    (gpr s 0 + memLoad s.external Global.rto_ns 64)
    (pinnedd8e p.wide) ⟨p.ip,a.read (x := Global.rto_ns) (by decide)⟩ rfl rfl
  have w := (a.same pb.mem).write (x := Global.rto_deadline) (n := 8) (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := opd95 p.wide) pb.toAt 0xd9c Global.rto_deadline
    (gpr b 0) w (by decide) (pinnedd95 p.wide) ⟨pb.ip,w⟩ rfl rfl
  have ac := (a.same pb.mem).keep sc.change
  obtain ⟨d,pd,gd⟩ := (CertPath.start pc).edit (op := opd9c p.wide) 0xda2 1
    ((memLoad c.external Global.snd_nxt 32).setWidth 64)
    (pinnedd9c p.wide) ⟨pc.ip,ac.read (x := Global.snd_nxt) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := opda2 p.wide) 0xda8 0
    ((memLoad d.external Global.snd_una 32).setWidth 64)
    (pinnedda2 p.wide) ⟨pd.ip,(ac.same pd.mem).read (x := Global.snd_una) (by decide)⟩ rfl rfl
  refine ⟨t,pt.toAt,pb.walk.join (.cons sc.cert pt.walk),⟨?_,?_⟩,?_,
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport
