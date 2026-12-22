import Harness.Proofs.ProcessTransportCounters
import Harness.Proofs.ProcessTransportPushIdle

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

def errorWord : Word := 0x10002e000
def missedDeadline : Word := 0x100027191
def refusedFrame : Word := 0x100027352
def transmitFailed : Word := 0x1000277a5

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t : X86.State σ}

theorem sendDeadline (p : At s 0x751) :
    ∃ t, CertPath s t 0x422 ∧ gpr t 0 = missedDeadline ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op751 p.wide) 0x758 0 missedDeadline
    (pinned751 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op758 p.wide) 0x422
    (pinned758 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j free
  rw [gt,ga,setReg,ite_eq_right (by simpa using free)]

theorem sendDenied (p : At s 0x716) :
    ∃ t, CertPath s t 0x422 ∧ gpr t 0 = refusedFrame ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op716 p.wide) 0x71d 0 refusedFrame
    (pinned716 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op71d p.wide) 0x422
    (pinned71d p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j free
  rw [gt,ga,setReg,ite_eq_right (by simpa using free)]

theorem sendError (p : At s 0x745) :
    ∃ t, CertPath s t 0x422 ∧ gpr t 0 = transmitFailed ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op745 p.wide) 0x74c 0 transmitFailed
    (pinned745 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op74c p.wide) 0x422
    (pinned74c p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j free
  rw [gt,ga,setReg,ite_eq_right (by simpa using free)]

variable [Separate σ]

theorem selectFailure (p : At s 0x709) (w : CounterAccess s denialCounter) :
    ∃ t, At t 0x422 ∧ CertWalk s t ∧ Keep s t [0] ∧
      gpr t 0 = (if gpr s 0 = -13 then refusedFrame else transmitFailed) ∧
      Binary.Change s t denialCounter.toNat (denialCounter.toNat+8) ∧
      memLoad t.external denialCounter 64 = memLoad s.external denialCounter 64 +
        (if gpr s 0 = -13 then 1 else 0) := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op709 p.wide) 0x70d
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
    refine ⟨t,pt.toAt,pb.walk.join (.cons sc.cert pt.walk),?_,by rw [ite_eq_left denied]; exact v,
      (d.then sc.change).then (.still pt.mem),?_⟩
    · intro j free
      rw [k j free,sc.regs,gb,ga]
    · rw [ite_eq_left denied,pt.mem,readBack sc.toPutBlock (by decide) (by decide),pb.mem]
  · rw [show (gpr s 0 == (-13 : Word)) = false by simpa using denied] at pb
    obtain ⟨t,pt,v,k⟩ := sendError pb.toAt
    refine ⟨t,pt.toAt,pb.walk.join pt.walk,?_,by rw [ite_eq_right denied]; exact v,
      .still (pt.mem.trans pb.mem),by rw [ite_eq_right denied,pt.mem,pb.mem]; exact (BitVec.add_zero _).symm⟩
    intro j free
    rw [k j free,gb,ga]

theorem setFailure (p : At s 0x422)
    (err : DataWritable s errorWord 8) (state : DataWritable s netState 4) :
    ∃ a b t, PacketStore s a 0x429 errorWord (gpr s 0) ∧
      PacketStore a b 0x433 netState (4#32) ∧ CertPath b t 0x736 ∧
      Keep s t [0] ∧ gpr t 0 = 0xffffffff ∧
      memLoad t.external netState 32 = 4 ∧ memLoad t.external errorWord 64 = gpr s 0 := by
  obtain ⟨a,pa,sa⟩ := packetStore (op := op422 p.wide) p 0x429 errorWord (gpr s 0)
    err (by decide) (pinned422 p.wide) ⟨p.ip,err⟩ rfl rfl
  have w := sa.change.write state
  obtain ⟨b,pb,sb⟩ := packetStore (op := op429 p.wide) pa 0x433 netState (4#32)
    w (by decide) (pinned429 p.wide) ⟨pa.ip,w⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := (CertPath.start pb).edit (op := op433 p.wide) 0x438 0 0xffffffff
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport
