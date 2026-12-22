import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.SpecSupport.Network.TCP.Queue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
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
theorem wordSub {n k : Nat} (le : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  conv => lhs; lhs; rw [← Nat.sub_add_cancel le,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem ackArgs [zone : SiteScope] (q : Queue) (k : Nat) (p : At s 0xf16)
    (count : (dword s 0).toNat = k) (fits : k ≤ q.buf.length)
    (read : DataReadable s 0x10002f2a0 8)
    (len : memLoad s.external 0x10002f2a0 64 = BitVec.ofNat 64 q.buf.length) :
    ∃ t, CertPath s t 0xf30 ∧ dword t 3 = dword s 7 ∧ gpr t 14 = BitVec.ofNat 64 k ∧
      gpr t 7 = 0x10002f320 ∧ gpr t 6 = bump 0x10002f320 k ∧
      gpr t 2 = BitVec.ofNat 64 (q.buf.drop k).length ∧ Keep s t [2,3,6,7,14] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opf16 p.wide) 0xf18 3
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport
