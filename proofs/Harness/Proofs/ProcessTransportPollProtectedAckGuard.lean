import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollAckGuard
import Harness.Proofs.ProcessTransportPollArgs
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
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

omit [Bindings] in
private theorem narrow32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp

theorem ackGuard (q : Queue) (ack : UInt32) (p : At s 0xef7)
    (arg : dword s 7 = ack.toBitVec)
    (ru : DataReadable s 0x10002f2c0 4) (rn : DataReadable s 0x10002f2bc 4)
    (una : memLoad s.external 0x10002f2c0 32 = q.una.toBitVec)
    (nxt : memLoad s.external 0x10002f2bc 32 = q.nxt.toBitVec) :
    ∃ t, StablePath 0 s t
      (if distance q.una ack = 0 ∨ q.flight < distance q.una ack then 0xf76 else 0xf0f) ∧
      (dword t 0).toNat = distance q.una ack ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opef7 p.wide) 0xefd 1
    ((memLoad s.external 0x10002f2c0 32).setWidth 64)
    (pinnedef7 p.wide) ⟨p.ip,ru⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opefd p.wide) 0xeff 0
    ((dword a 7).setWidth 64) (pinnedefd p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := StablePath.editEffect (op := opeff p.wide) pb 0xf01 0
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

theorem ackArgs (q : Queue) (k : Nat) (p : At s 0xf16)
    (count : (dword s 0).toNat = k) (fits : k ≤ q.buf.length)
    (read : DataReadable s 0x10002f2a0 8)
    (len : memLoad s.external 0x10002f2a0 64 = BitVec.ofNat 64 q.buf.length) :
    ∃ t, StablePath 0 s t 0xf30 ∧ dword t 3 = dword s 7 ∧ gpr t 14 = BitVec.ofNat 64 k ∧
      gpr t 7 = 0x10002f320 ∧ gpr t 6 = bump 0x10002f320 k ∧
      gpr t 2 = BitVec.ofNat 64 (q.buf.drop k).length ∧ Keep s t [2,3,6,7,14] := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opf16 p.wide) 0xf18 3
    ((dword s 7).setWidth 64) (pinnedf16 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opf18 p.wide) 0xf1b 14
    ((dword a 0).setWidth 64) (pinnedf18 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opf1b p.wide) 0xf22 7 0x10002f320
    (pinnedf1b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opf22 p.wide) 0xf26 6
    (gpr c 7 + (gpr c 14 <<< 0) + 0) (pinnedf22 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := opf26 p.wide) 0xf2d 2
    (memLoad d.external 0x10002f2a0 64) (pinnedf26 p.wide)
    ⟨pd.ip,read.of_external_eq pd.mem⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := opf2d p.wide) 0xf30 2
    (gpr e 2 - gpr e 14) (pinnedf2d p.wide) pe.ip rfl rfl
  have index : gpr c 14 = BitVec.ofNat 64 k := by
    rw [gc,gb]
    change (dword a 0).setWidth 64 = _
    have eq : dword a 0 = dword s 0 := by unfold dword; rw [ga]; rfl
    rw [eq,← count,BitVec.ofNat_toNat]
  have dst : gpr c 7 = 0x10002f320 := by rw [gc]; rfl
  have off : gpr e 14 = BitVec.ofNat 64 k := by rw [ge,gd]; exact index
  have old : gpr e 2 = BitVec.ofNat 64 q.buf.length := by rw [ge,pd.mem,len]; rfl
  refine ⟨t,pt,?_,by rw [gt]; exact off,by rw [gt,ge,gd]; exact dst,?_,?_,?_⟩
  · unfold dword
    rw [gt,ge,gd,gc,gb,ga]
    change ((dword s 7).setWidth 64).setWidth 32 = _
    simp [dword]
  · rw [gt,ge,gd,index,dst,BitVec.shiftLeft_zero]
    exact BitVec.add_zero (bump 0x10002f320 k)
  · rw [gt,old,off,List.length_drop]
    exact wordSub fits
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2.1,free.2.2.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
