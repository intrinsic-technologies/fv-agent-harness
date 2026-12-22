import Harness.Proofs.ProcessTransportEntry
import Harness.Proofs.ProcessTransportFailure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t root : X86.State σ} {n j : Nat} {vs : List Word}

theorem txStart (p : At s 0x6cd) :
    ∃ t, CertPath s t 0x6d6 ∧ Keep s t [3,15] ∧ gpr t 3 = 0 ∧ gpr t 15 = txf := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op6cd p.wide) 0x6cf 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned6cd p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op6cf p.wide) 0x6d6 15 txf
    (pinned6cf p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,ga,BitVec.xor_self]; rfl,by rw [gt]; rfl⟩
  intro k free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [gt,ga,setReg,free.1,free.2,ite_false]

theorem txSuccess (p : At s 0x734) :
    ∃ t, CertPath s t 0x736 ∧ Keep s t [0] ∧ gpr t 0 = 0 := by
  obtain ⟨t,pt,gt⟩ := (CertPath.start p).edit (op := op734 p.wide) 0x736 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinned734 p.wide) p.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,BitVec.xor_self]; rfl⟩
  intro k free
  simp only [List.mem_singleton] at free
  simp only [gt,setReg,free,ite_false]

variable [DataModel σ]

theorem txCheck (p : At s 0x6d6) :
    ∃ t, CertPath s t (if octet s 3 &&& 63 = 0 then 0x6db else 0x6e4) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op6d6 p.wide) 0x6d9
    (pinned6d6 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6d9 p.wide) 0x6e4 0x6db 5
    (pinned6d9 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((octet s 3 &&& 63) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases hit : octet s 3 &&& 63 = 0
  · rw [ite_eq_left hit]
    rw [beq_iff_eq.mpr hit] at pt
    exact pt
  · rw [ite_eq_right hit]
    rw [beq_eq_false_iff_ne.mpr hit] at pt
    exact pt

theorem txDeadlineResult (p : At s 0x6e0) :
    ∃ t, CertPath s t (if dword s 0 = 0 then 0x751 else 0x6e4) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op6e0 p.wide) 0x6e2
    (pinned6e0 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6e2 p.wide) 0x751 0x6e4 4
    (pinned6e2 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  exact ⟨t,by simpa only [beq_iff_eq] using pt,gt.trans ga⟩

theorem sendExit [StackModel σ] (p : Fr s 0x736 n [])
    (upper : Upper s (stackPtr root - 48) (sendSlots root (pcAt j :: vs)))
    (depth : (stackPtr s).toNat + 88 = (stackPtr root).toNat)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ t, Fr t j 0 vs ∧ CertWalk s t ∧ Kept root t ∧
      stackPtr t = stackPtr root + 8 ∧ gpr t 0 = gpr s 0 ∧ t.external = s.external := by
  have h : At s 0x736 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (CertPath.start h).edit (op := op736 p.wide) 0x73a 4
    (gpr s 4 + 40) (pinned736 p.wide) p.rip rfl rfl
  have sp : stackPtr a = stackPtr s + 40 := by change gpr a 4 = _; rw [ga]; rfl
  have high := p.bank.free.low
  have small := (stackPtr root).isLt
  have value : (stackPtr a).toNat = (stackPtr s).toNat + 40 := by
    rw [sp,BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  have saved : stackPtr a = stackPtr root - 48 := by
    apply BitVec.eq_of_toNat_eq
    rw [value,BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr root).toNat; omega)]
    change _ = (stackPtr root).toNat - 48
    omega
  have frame : Fr a 0x73a 0 (sendSlots root (pcAt j :: vs)) :=
    ⟨pa.mapped,p.wide,pa.ready,pa.ip,⟨by rw [Lower]; omega,by
      rw [saved]
      exact upper.move (.still (lo := 0) pa.mem) (Nat.zero_le _)⟩⟩
  obtain ⟨t,pt,cert,kept,st,res,same⟩ := sendRestore (root := root) frame limit safe
  refine ⟨t,pt,pa.walk.join cert,kept,?_,by rw [res,ga]; rfl,same.trans pa.mem⟩
  rw [st,saved,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
