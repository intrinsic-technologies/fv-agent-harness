import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ServiceSecureTimeCheck
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem dispatch (p : At s 0xe06) (rd : DataReadable s 0x10002f2a8 8) :
    ∃ t, CertPath s t
      (if memLoad s.external 0x10002f2a8 64 = 0 then 0xe12 else 0xe56) ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external 0x10002f2a8 64) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope06 p.wide) 0xe0d 0
    (memLoad s.external 0x10002f2a8 64) (pinnede06 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := ope0d p.wide) 0xe10
    (pinnede0d p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := ope10 p.wide) 0xe56 0xe12 5
    (pinnede10 p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 0 &&& gpr a 0) == 0) := e.flags.2.2.2.1
  have val : gpr a 0 = memLoad s.external 0x10002f2a8 64 := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,val] at pt
  exact ⟨t,by simpa using pt,gt.trans (gb.trans ga)⟩

omit [DataModel σ] in
theorem selectCount (p : At s 0xe56) :
    ∃ t, CertPath s t 0xe60 ∧ Keep s t [3] ∧
      (gpr t 3).toNat = min (gpr s 0).toNat (gpr s 15).toNat := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := ope56 p.wide) 0xe59 (pinnede56 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := CertPath.editEffect (op := ope59 p.wide) pa 0xe5c 3 (gpr a 15)
    (pinnede59 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := ope5c p.wide) 0xe60 3
    (if CoreTransfer.cond b 2 then gpr b 0 else gpr b 3) (pinnede5c p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 15) := sameFlags ea.flags
  have copy : CoreTransfer.status b = CoreTransfer.status a :=
    eb.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    simp only [List.mem_singleton] at free
    rw [gt,gb,ga]
    simp only [setReg,free,ite_false]
  rw [CoreTransfer.cond,condHolds_2,copy,f,Refine.cmpSpec_CF] at gt
  rw [gt,gb,ga]
  change (if decide ((gpr s 0).toNat < (gpr s 15).toNat) then gpr s 0 else gpr s 15).toNat = _
  by_cases lt : (gpr s 0).toNat < (gpr s 15).toNat
  · rw [ite_eq_left (decide_eq_true lt),Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [ite_eq_right (by rw [decide_eq_false lt]; decide),Nat.min_eq_right (Nat.le_of_not_gt lt)]

theorem loadHead (p : At s 0xe60) (rd : DataReadable s 0x10002f2b0 8) :
    ∃ t, CertPath s t (if gpr s 15 = 0 then 0xe8b else 0xe6c) ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external 0x10002f2b0 64) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope60 p.wide) 0xe67 1
    (memLoad s.external 0x10002f2b0 64) (pinnede60 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := ope67 p.wide) 0xe6a
    (pinnede67 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := ope6a p.wide) 0xe8b 0xe6c 4
    (pinnede6a p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 15 &&& gpr a 15) == 0) := e.flags.2.2.2.1
  have val : gpr a 15 = gpr s 15 := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,val] at pt
  exact ⟨t,by simpa using pt,gt.trans (gb.trans ga)⟩

omit [DataModel σ] in
theorem startCopy (p : At s 0xe6c) :
    ∃ t, CertPath s t 0xe75 ∧ gpr t = setReg (setReg (gpr s) 2 0) 6 0x10004f320 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope6c p.wide) 0xe6e 2
    ((dword s 2 ^^^ dword s 2).setWidth 64) (pinnede6c p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := ope6e p.wide) 0xe75 6 0x10004f320
    (pinnede6e p.wide) pa.ip rfl rfl
  rw [BitVec.xor_self] at ga
  exact ⟨t,pt,by rw [gt,ga]; rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
