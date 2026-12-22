import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ServiceSecureSend

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure
open Http.Cpu (At)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {n : Nat} {vs : List Word} {xs : Bytes}

theorem writeCheck (p : At s 0x1764) (limit : (gpr s 13).toNat = part xs) :
    (∃ t, Path s t 0x177c ∧ Keep s t [0] ∧ ¬writeOK (dword s 0) xs) ∨
    (∃ t, Path s t 0x176f ∧ Keep s t [0] ∧ writeOK (dword s 0) xs ∧
      (gpr t 0).toNat = (dword s 0).toNat) := by
  obtain ⟨a,pa,ga,ea⟩ := (Path.start p).plain (op := op1764 p.wide) 0x1766
    (pinned1764 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op1766 p.wide) 0x177c 0x1768 14
    (pinned1766 p.wide) pa.ip rfl rfl
  have f : cond a 14 = decide ((dword s 0).toInt ≤ 0) := by
    have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := ea.flags.2.2.2.1
    have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
    have ov : (CoreTransfer.status a).OF = false := ea.flags.2.2.2.2.2
    rw [CoreTransfer.cond,condHolds_14,z,sign,ov,BitVec.and_self,wordNonpositive]
  rw [f] at pb
  by_cases pos : 0 < (dword s 0).toInt
  case neg =>
    rw [decide_eq_true (by omega)] at pb
    exact .inl ⟨b,pb,fun j _ => congrFun (gb.trans ga) j,fun bad => pos bad.1⟩
  rw [decide_eq_false (by omega)] at pb
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1768 p.wide) 0x176a 0
    ((dword b 0).setWidth 64) (pinned1768 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op176a p.wide) 0x176d
    (pinned176a p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op176d p.wide) 0x177c 0x176f 2
    (pinned176d p.wide) pd.ip rfl rfl
  have kept : Keep s t [0] := by
    intro j hj; rw [gt,gd,gc,gb,ga,setReg,ite_eq_right (by simpa using hj)]
  have count : (gpr c 0).toNat = (dword s 0).toNat := by
    rw [gc,dword,gb,ga]
    exact BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)
  have test : cond d 2 = decide (part xs < (dword s 0).toNat) := by
    have fd : CoreTransfer.status d = cmpSpec (gpr c 13) (gpr c 0) := sameFlags ed.flags
    have same : gpr c 13 = gpr s 13 := by rw [gc,gb,ga]; rfl
    rw [CoreTransfer.cond,condHolds_2,fd,Refine.cmpSpec_CF,count,same,limit]
  rw [test] at pt
  by_cases long : part xs < (dword s 0).toNat
  · rw [decide_eq_true long] at pt
    exact .inl ⟨t,pt,kept,fun bad => Nat.not_lt.mpr bad.2 long⟩
  rw [decide_eq_false long] at pt
  exact .inr ⟨t,pt,kept,⟨pos,by omega⟩,by rw [gt,gd,count]⟩

theorem advanceWrite (p : At s 0x176f) (count : (gpr s 0).toNat = n)
    (len : (gpr s 14).toNat = xs.length) (bound : n ≤ xs.length) :
    ∃ t, Path s t (if n = xs.length then 0x1777 else 0x1728) ∧
      Keep s t [14,15] ∧ gpr t 15 = bump (gpr s 15) n ∧
      (gpr t 14).toNat = (xs.drop n).length := by
  obtain ⟨a,pa,ga⟩ := (Path.start p).edit (op := op176f p.wide) 0x1772 15
    (gpr s 15 + gpr s 0) (pinned176f p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.editEffect (op := op1772 p.wide) 0x1775 14
    (gpr a 14 - gpr a 0) (pinned1772 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op1775 p.wide) 0x1728 0x1777 5
    (pinned1775 p.wide) pb.ip rfl rfl
  have f : cond b 5 = !decide (n = xs.length) := by
    have fb : CoreTransfer.status b = cmpSpec (gpr a 14) (gpr a 0) := sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_5,fb,cmpSpec_ZF,ga]
    change (!(gpr s 14 == gpr s 0)) = _
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,len,count,decide_eq_true_eq,eq_comm]
  rw [f] at pt
  have pc : (if (!decide (n = xs.length)) then 0x1728 else 0x1777 : Nat) =
      (if n = xs.length then 0x1777 else 0x1728) := by simp
  rw [pc] at pt
  refine ⟨t,pt,?_,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,gb,ga,setReg,ite_eq_right hj.1,setReg,ite_eq_right hj.2]
  · rw [gt,gb,ga,bump,← count,BitVec.ofNat_toNat]; rfl
  · rw [gt,gb,ga,List.length_drop]
    change (gpr s 14 - gpr s 0).toNat = _
    have le : gpr s 0 ≤ gpr s 14 := by rw [BitVec.le_def,len,count]; exact bound
    rw [BitVec.toNat_sub_of_le le,len,count]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
