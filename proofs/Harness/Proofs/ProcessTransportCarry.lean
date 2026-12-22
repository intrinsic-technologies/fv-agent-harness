import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.SpecSupport.Network.TCP.Fold
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

omit [Bindings] in
theorem carry32 (x : BitVec 32) :
    ((x &&& 65535#32) + (x >>> (16 : Nat))).toNat = carry x.toNat := by
  rw [BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_ushiftRight]
  change ((x.toNat &&& (2^16 - 1)) + (x.toNat >>> 16)) % 4294967296 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have hx : x.toNat < 4294967296 := x.isLt
  unfold carry
  omega

def FoldStep (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (top stop : Nat) (acc tmp : Reg) :=
  ∀ {s : X86.State σ}, At s top → gpr s 1 = 65535 →
    ∃ t, CertPath s t (if 65535 < carry (dword s acc).toNat then top else stop) ∧
      (dword t acc).toNat = carry (dword s acc).toNat ∧
      gpr t 1 = 65535 ∧ Keep s t [acc,1,tmp]

omit [DataModel σ] in
theorem finishCarry {top stop : Nat} {acc tmp : Reg} (next : FoldStep σ top stop acc tmp)
    (p : At s top) (mask : gpr s 1 = 65535) :
    ∃ t, CertPath s t stop ∧ (dword t acc).toNat = carry (carry (dword s acc).toNat) ∧
      Keep s t [acc,1,tmp] := by
  obtain ⟨a,pa,va,ma,ka⟩ := next p mask
  by_cases more : 65535 < carry (dword s acc).toNat
  · rw [ite_eq_left more] at pa
    obtain ⟨t,pt,vt,_,kt⟩ := next pa.toAt ma
    have small : ¬65535 < carry (carry (dword s acc).toNat) := by
      have := (dword s acc).isLt
      unfold carry
      omega
    rw [va,ite_eq_right small] at pt
    exact ⟨t,pa.join pt,by rw [vt,va],fun j h => (kt j h).trans (ka j h)⟩
  · rw [ite_eq_right more] at pa
    refine ⟨a,pa,?_,ka⟩
    rw [va]
    unfold carry at *
    omega

omit [Bindings] in
private theorem narrow (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp

theorem tcpStep : FoldStep σ 0x6b3 0x6c0 0 2 := by
  intro s p mask
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op6b3 p.wide) 0x6b5 2
    ((dword s 0).setWidth 64) (pinned6b3 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op6b5 p.wide) 0x6b8 2
    (((dword a 2) >>> 16).setWidth 64) (pinned6b5 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op6b8 p.wide) 0x6ba 0
    (((dword b 0) &&& dword b 1).setWidth 64) (pinned6b8 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op6ba p.wide) 0x6bc 0
    (((dword c 0) + dword c 2).setWidth 64) (pinned6ba p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op6bc p.wide) 0x6be
    (pinned6bc p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op6be p.wide) 0x6b3 0x6c0 7
    (pinned6be p.wide) pe.ip rfl rfl
  have val : (dword d 0).toNat = carry (dword s 0).toNat := by
    have ha : dword a 2 = dword s 0 := by
      unfold dword
      rw [ga]
      exact narrow _
    have hb : dword b 0 = dword s 0 := by unfold dword; rw [gb,ga]; rfl
    have mb : dword b 1 = 65535 := by
      unfold dword
      rw [gb,ga]
      change (gpr s 1).setWidth 32 = _
      rw [mask]; rfl
    have hc : dword c 2 = (dword s 0 >>> 16) := by
      rw [← ha]
      unfold dword
      rw [gc,gb]
      exact narrow _
    have mc : dword c 0 = (dword s 0 &&& 65535) := by
      rw [← hb,← mb]
      unfold dword
      rw [gc]
      exact narrow _
    unfold dword
    rw [gd]
    change ((((dword c 0 + dword c 2).setWidth 64).setWidth 32)).toNat = _
    rw [narrow,mc,hc]
    exact carry32 (dword s 0)
  have md : gpr d 1 = 65535 := by rw [gd,gc,gb,ga]; exact mask
  have branch : cond e 7 = !decide ((dword d 0).toNat ≤ (dword d 1).toNat) := by
    have spec : CoreTransfer.status e = cmpSpec (dword d 0) (dword d 1) := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_7,spec,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  have m : (dword d 1).toNat = 65535 := by unfold dword; rw [md]; rfl
  rw [branch,val,m] at pt
  refine ⟨t,?_,?_,by rw [gt,ge]; exact md,?_⟩
  · by_cases more : 65535 < carry (dword s 0).toNat
    · rw [ite_eq_left more]
      rw [decide_eq_false (Nat.not_le.mpr more)] at pt
      exact pt
    · rw [ite_eq_right more]
      rw [decide_eq_true (Nat.le_of_not_lt more)] at pt
      exact pt
  · unfold dword
    rw [gt,ge]
    exact val
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.2,ite_false]

theorem ipStep : FoldStep σ 0x534 0x544 7 8 := by
  intro s p mask
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op534 p.wide) 0x537 8
    ((dword s 7).setWidth 64) (pinned534 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op537 p.wide) 0x53b 8
    (((dword a 8) >>> 16).setWidth 64) (pinned537 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op53b p.wide) 0x53d 7
    (((dword b 7) &&& dword b 1).setWidth 64) (pinned53b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op53d p.wide) 0x540 7
    (((dword c 7) + dword c 8).setWidth 64) (pinned53d p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op540 p.wide) 0x542
    (pinned540 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op542 p.wide) 0x534 0x544 7
    (pinned542 p.wide) pe.ip rfl rfl
  have val : (dword d 7).toNat = carry (dword s 7).toNat := by
    have ha : dword a 8 = dword s 7 := by
      unfold dword
      rw [ga]
      exact narrow _
    have hb : dword b 7 = dword s 7 := by unfold dword; rw [gb,ga]; rfl
    have mb : dword b 1 = 65535 := by
      unfold dword
      rw [gb,ga]
      change (gpr s 1).setWidth 32 = _
      rw [mask]; rfl
    have hc : dword c 8 = (dword s 7 >>> 16) := by
      rw [← ha]
      unfold dword
      rw [gc,gb]
      exact narrow _
    have mc : dword c 7 = (dword s 7 &&& 65535) := by
      rw [← hb,← mb]
      unfold dword
      rw [gc]
      exact narrow _
    unfold dword
    rw [gd]
    change ((((dword c 7 + dword c 8).setWidth 64).setWidth 32)).toNat = _
    rw [narrow,mc,hc]
    exact carry32 (dword s 7)
  have md : gpr d 1 = 65535 := by rw [gd,gc,gb,ga]; exact mask
  have branch : cond e 7 = !decide ((dword d 7).toNat ≤ (dword d 1).toNat) := by
    have spec : CoreTransfer.status e = cmpSpec (dword d 7) (dword d 1) := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_7,spec,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  have m : (dword d 1).toNat = 65535 := by unfold dword; rw [md]; rfl
  rw [branch,val,m] at pt
  refine ⟨t,?_,?_,by rw [gt,ge]; exact md,?_⟩
  · by_cases more : 65535 < carry (dword s 7).toNat
    · rw [ite_eq_left more]
      rw [decide_eq_false (Nat.not_le.mpr more)] at pt
      exact pt
    · rw [ite_eq_right more]
      rw [decide_eq_true (Nat.le_of_not_lt more)] at pt
      exact pt
  · unfold dword
    rw [gt,ge]
    exact val
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
