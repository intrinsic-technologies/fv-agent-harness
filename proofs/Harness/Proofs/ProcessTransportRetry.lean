import Harness.Proofs.ProcessTransportTxReturn
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem txResult (p : At s 0x6f4) :
    ∃ t, CertPath s t (if gpr s 0 = gpr s 14 then 0x722 else 0x6f9) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op6f4 p.wide) 0x6f7
    (pinned6f4 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6f7 p.wide) 0x722 0x6f9 4
    (pinned6f7 p.wide) pa.ip rfl rfl
  have flags : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 14) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_4,flags,cmpSpec_ZF] at pt
  exact ⟨t,by simpa only [beq_iff_eq] using pt,gt.trans ga⟩

theorem retryGuard (p : At s 0x6f9) :
    ∃ t, CertPath s t (if (dword s 3).toNat < 1000000 then 0x701 else 0x709) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op6f9 p.wide) 0x6ff
    (pinned6f9 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op6ff p.wide) 0x709 0x701 7
    (pinned6ff p.wide) pa.ip rfl rfl
  have flag : cond a 7 = !decide ((dword s 3).toNat ≤ 999999) := by
    have f : CoreTransfer.status a = cmpSpec (dword s 3) (999999 : BitVec 32) := sameFlags ea.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl
  rw [flag] at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases more : (dword s 3).toNat < 1000000
  · rw [ite_eq_left more]
    rw [decide_eq_true (by omega : (dword s 3).toNat ≤ 999999)] at pt
    exact pt
  · rw [ite_eq_right more]
    rw [decide_eq_false (by omega : ¬ (dword s 3).toNat ≤ 999999)] at pt
    exact pt

theorem onEagain (p : At s 0x701) (lt : (dword s 3).toNat < 1000000) :
    ∃ t, CertPath s t (if gpr s 0 = -11 then 0x6d6 else 0x709) ∧
      (dword t 3).toNat = (dword s 3).toNat+1 ∧ Keep s t [3] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op701 p.wide) 0x703 3
    ((dword s 3 + 1).setWidth 64) (pinned701 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op703 p.wide) 0x707
    (pinned703 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op707 p.wide) 0x6d6 0x709 4
    (pinned707 p.wide) pb.ip rfl rfl
  have flag : CoreTransfer.status b = cmpSpec (gpr a 0) (-11 : Word) := sameFlags eb.flags
  have same : gpr a 0 = gpr s 0 := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,flag,cmpSpec_ZF,same] at pt
  refine ⟨t,by simpa only [beq_iff_eq] using pt,?_,?_⟩
  · have val : dword t 3 = dword s 3 + 1 := by
      unfold dword
      rw [gt,gb,ga]
      exact CoreTransfer.low32 _
    rw [val,BitVec.toNat_add]
    change ((dword s 3).toNat + 1) % 4294967296 = _
    omega
  · intro k free
    simp only [List.mem_singleton] at free
    rw [gt,gb,ga]
    simp only [setReg,free,ite_false]

theorem failedTx (p : At s 0x6f9) :
    ∃ t, CertPath s t (if (dword s 3).toNat < 1000000 ∧ gpr s 0 = -11
      then 0x6d6 else 0x709) ∧ Keep s t [3] ∧
      (gpr s 0 = -11 → (dword s 3).toNat < 1000000 →
        (dword t 3).toNat = (dword s 3).toNat + 1) := by
  obtain ⟨a,pa,ga⟩ := retryGuard p
  by_cases more : (dword s 3).toNat < 1000000
  · rw [ite_eq_left more] at pa
    have av : dword a 3 = dword s 3 := by unfold dword; rw [ga]
    obtain ⟨t,pt,val,kt⟩ := onEagain pa.toAt (by rw [av]; exact more)
    rw [ga] at pt
    rw [av] at val
    simp only [more,true_and]
    exact ⟨t,pa.join pt,fun k free => (kt k free).trans (congrFun ga k),fun _ _ => val⟩
  · rw [ite_eq_right more] at pa
    refine ⟨a,?_,fun k _ => congrFun ga k,fun _ lt => (more lt).elim⟩
    rw [ite_eq_right (fun h => more h.1)]
    exact pa

end JobChannel.HTTPS.Agent.ServiceElf.Transport
