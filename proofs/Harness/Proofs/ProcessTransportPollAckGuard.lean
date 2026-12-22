import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ServiceSecureTimeCheck
import Harness.Proofs.SpecSupport.Network.TCP.Queue
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

omit [Bindings] in
private theorem narrow32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp

theorem ackGuard [zone : SiteScope] (q : Queue) (ack : UInt32) (p : At s 0xef7)
    (arg : dword s 7 = ack.toBitVec)
    (ru : DataReadable s 0x10002f2c0 4) (rn : DataReadable s 0x10002f2bc 4)
    (una : memLoad s.external 0x10002f2c0 32 = q.una.toBitVec)
    (nxt : memLoad s.external 0x10002f2bc 32 = q.nxt.toBitVec) :
    ∃ t, CertPath s t
      (if distance q.una ack = 0 ∨ q.flight < distance q.una ack then 0xf76 else 0xf0f) ∧
      (dword t 0).toNat = distance q.una ack ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opef7 p.wide) 0xefd 1
    ((memLoad s.external 0x10002f2c0 32).setWidth 64)
    (pinnedef7 p.wide) ⟨p.ip,ru⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opefd p.wide) 0xeff 0
    ((dword a 7).setWidth 64) (pinnedefd p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := CertPath.editEffect (op := opeff p.wide) pb 0xf01 0
    ((dword b 0 - dword b 1).setWidth 64) (pinnedeff p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := opf01 p.wide) 0xf76 0xf03 4
    (pinnedf01 p.wide) pc.ip rfl rfl
  have ackB : dword b 0 = ack.toBitVec := by
    unfold dword
    rw [gb]
    change ((dword a 7).setWidth 64).setWidth 32 = _
    rw [narrow32,dword,ga]
    exact arg
  have unaB : dword b 1 = q.una.toBitVec := by
    unfold dword
    rw [gb,ga,una]
    exact narrow32 _
  have delta : (dword b 0 - dword b 1).toNat = distance q.una ack := by
    rw [ackB,unaB]
    rfl
  have countD : (dword d 0).toNat = distance q.una ack := by
    unfold dword
    rw [gd,gc]
    change (((dword b 0 - dword b 1).setWidth 64).setWidth 32).toNat = _
    rw [narrow32,delta]
  have duplicate : cond c 4 = decide (distance q.una ack = 0) := by
    have z : (CoreTransfer.status c).ZF = ((dword b 0 - dword b 1) == 0) := ec.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,
      delta,decide_eq_true_eq]
    rfl
  rw [duplicate] at pd
  by_cases zero : distance q.una ack = 0
  · rw [decide_eq_true zero] at pd
    rw [ite_eq_left (Or.inl zero)]
    refine ⟨d,pd,countD,?_⟩
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,ite_false]
  rw [decide_eq_false zero] at pd
  obtain ⟨e,pe,ge⟩ := pd.edit (op := opf03 p.wide) 0xf09 2
    ((memLoad d.external 0x10002f2bc 32).setWidth 64)
    (pinnedf03 p.wide) ⟨pd.ip,rn.of_external_eq pd.mem⟩ rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := opf09 p.wide) 0xf0b 2
    ((dword e 2 - dword e 1).setWidth 64) (pinnedf09 p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg,eg⟩ := pf.plain (op := opf0b p.wide) 0xf0d
    (pinnedf0b p.wide) pf.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pg.branch (op := opf0d p.wide) 0xf76 0xf0f 7
    (pinnedf0d p.wide) pg.ip rfl rfl
  have flight : (dword f 2).toNat = q.flight := by
    have unaE : dword e 1 = q.una.toBitVec := by
      unfold dword
      rw [ge,gd,gc]
      exact unaB
    have nxtE : dword e 2 = q.nxt.toBitVec := by
      unfold dword
      rw [ge,pd.mem,nxt]
      exact narrow32 _
    unfold dword
    rw [gf]
    change (((dword e 2 - dword e 1).setWidth 64).setWidth 32).toNat = _
    rw [narrow32,nxtE,unaE]
    rfl
  have countF : (dword f 0).toNat = distance q.una ack := by
    unfold dword
    rw [gf,ge]
    exact countD
  have outside : cond g 7 = !decide (distance q.una ack ≤ q.flight) := by
    have flags : CoreTransfer.status g = cmpSpec (dword f 0) (dword f 2) := sameFlags eg.flags
    rw [CoreTransfer.cond,condHolds_7,flags,Refine.cmpSpec_CF,cmpSpec_ZF,
      Refine.toNat_lt_or_beq,countF,flight]
  rw [outside] at pt
  refine ⟨t,?_,by unfold dword; rw [gt,gg]; exact countF,?_⟩
  · by_cases large : q.flight < distance q.una ack
    · rw [ite_eq_left (Or.inr large)]
      rw [decide_eq_false (Nat.not_le.mpr large)] at pt
      exact pt
    · rw [ite_eq_right (not_or.mpr ⟨zero,large⟩)]
      rw [decide_eq_true (Nat.le_of_not_lt large)] at pt
      exact pt
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
