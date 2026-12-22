import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.Headline.TransportModel

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s : X86.State σ} {used total fill : Nat}

def count (used total fill : Nat) := min (total - used) (capacity - fill)

theorem countStep (p : At s 0xc69)
    (done : (gpr s 13).toNat = used) (length : (gpr s 14).toNat = total)
    (queued : (gpr s 7).toNat = fill) (bounded : used ≤ total) (room : fill ≤ capacity) :
    ∃ t, CertPath s t 0xc7e ∧ Keep s t [0,12] ∧
      (gpr t 12).toNat = count used total fill := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opc69 p.wide) 0xc6e 0 0x20000
    (pinnedc69 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc6e p.wide) 0xc71 0 (gpr a 0 - gpr a 7)
    (pinnedc6e p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc71 p.wide) 0xc74 12 (gpr b 14)
    (pinnedc71 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opc74 p.wide) 0xc77 12 (gpr c 12 - gpr c 13)
    (pinnedc74 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opc77 p.wide) 0xc7a
    (pinnedc77 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := opc7a p.wide) 0xc7e 12
    (if cond e 3 then gpr e 0 else gpr e 12) (pinnedc7a p.wide) pe.ip rfl rfl
  have remain : (gpr d 12).toNat = total - used := by
    rw [gd,gc,gb,ga]
    change (gpr s 14 - gpr s 13).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,done,length]; exact bounded),length,done]
  have space : (gpr d 0).toNat = capacity - fill := by
    rw [gd,gc,gb,ga]
    change ((0x20000 : Word) - gpr s 7).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,queued]; exact room),queued]; rfl
  have test : cond e 3 = !decide (total - used < capacity - fill) := by
    have flags : CoreTransfer.status e = cmpSpec (gpr d 12) (gpr d 0) := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_3,flags,Refine.cmpSpec_CF,remain,space]
  refine ⟨t,pt,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,hr.1,hr.2,ite_false]
  · rw [gt,ge,test,count]
    change (if !decide (total - used < capacity - fill) then gpr d 0 else gpr d 12).toNat = _
    by_cases lt : total - used < capacity - fill
    · rw [decide_eq_true lt,Nat.min_eq_left (Nat.le_of_lt lt)]; exact remain
    · rw [decide_eq_false lt,Nat.min_eq_right (Nat.le_of_not_gt lt)]; exact space

theorem copyArgs (p : At s 0xc7e) :
    ∃ t, CertPath s t 0xc8e ∧ Keep s t [2,3,6,7,15] ∧
      gpr t 7 = gpr s 7 + gpr s 1 ∧ gpr t 6 = gpr s 2 + gpr s 13 ∧
      gpr t 2 = gpr s 12 ∧ gpr t 3 = gpr s 2 ∧ gpr t 15 = gpr s 1 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opc7e p.wide) 0xc81 15 (gpr s 1)
    (pinnedc7e p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc81 p.wide) 0xc84 7 (gpr a 7 + gpr a 1)
    (pinnedc81 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc84 p.wide) 0xc87 3 (gpr b 2)
    (pinnedc84 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opc87 p.wide) 0xc8b 6
    (gpr c 2 + (gpr c 13 <<< 0) + 0) (pinnedc87 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := opc8b p.wide) 0xc8e 2 (gpr d 12)
    (pinnedc8b p.wide) pd.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2,ite_false]
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb,ga,BitVec.shiftLeft_zero]
    exact BitVec.add_zero (gpr s 2 + gpr s 13)
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb,ga]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
