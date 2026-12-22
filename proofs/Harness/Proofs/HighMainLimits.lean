import Harness.Proofs.HighMainGuestSpec
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Code
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes}

theorem elapsedPath (h : At s 0x4a95)
    (start : DataReadable s (gpr s 5 + (-64#64)) 8)
    (blocked : DataReadable s (gpr s 5 + (-41#64)) 1)
    {disabled : Bool} (binary : flag s = flagByte disabled) :
    ∃ t, ProtectedPath s t (if (began s).toNat ≤ (gpr s 0).toNat ∧ flag s = 0 then
        0x4aa8 else 0x4bf6) ∧
      gpr t 0 = gpr s 0 - began s ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga,f⟩ := (ProtectedPath.start h).editEffect (op := op4a95 h.wide) 0x4a99 0
    (gpr s 0 - began s) (pinned4a95 h.wide) ⟨h.ip,start⟩ rfl rfl
  have cf : cond a 2 = decide ((gpr s 0).toNat < (began s).toNat) := by
    rw [CoreTransfer.cond,condHolds_2]
    exact f.flags.1
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4a99 h.wide) 0x4a9c 1
    (mergeGPR 8 (flagByte (cond a 2)) (gpr a 1)) (pinned4a99 h.wide) pa.ip rfl rfl
  have bp : gpr b 5 = gpr s 5 := by rw [gb,ga]; rfl
  have same : flag b = flag s := by rw [flag,flag,bp,pb.mem]
  have r : DataReadable b (gpr b 5 + (-41#64)) 1 := by
    rw [bp]; exact blocked.of_external_eq pb.mem
  obtain ⟨c,pc,gc,_⟩ := pb.editEffect (op := op4a9c h.wide) 0x4a9f 1
    (mergeGPR 8 (low b 1 ||| flag b) (gpr b 1)) (pinned4a9c h.wide) ⟨pb.ip,r⟩ rfl rfl
  obtain ⟨d,pd,gd,z⟩ := pc.plain (op := op4a9f h.wide) 0x4aa2
    (pinned4a9f h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op4aa2 h.wide) 0x4bf6 0x4aa8 4
    (pinned4aa2 h.wide) pd.ip rfl rfl
  have flags : CoreTransfer.status d = cmpSpec (low c 1) 1 := sameFlags z.flags
  have byte : low c 1 = low b 1 ||| flag b := by rw [low,gc]; exact setWidth_mergeGPR8 _ _
  have octet : low b 1 = flagByte (cond a 2) := by rw [low,gb]; exact setWidth_mergeGPR8 _ _
  rw [CoreTransfer.cond,condHolds_4,flags,cmpSpec_ZF,byte,octet,cf,same,binary] at pt
  refine ⟨t,?_,by rw [gt,gd,gc,gb,ga]; rfl,?_⟩
  · rw [binary]
    by_cases earlier : (gpr s 0).toNat < (began s).toNat
    · rw [ite_eq_right (fun q => Nat.not_le_of_lt earlier q.1)]
      rw [decide_eq_true earlier] at pt
      cases disabled <;> exact pt
    · rw [decide_eq_false earlier] at pt
      simp only [Nat.le_of_not_lt earlier,true_and]
      cases disabled <;> exact pt
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2]

private theorem adjust (x : BitVec 32) :
    (((x.setWidth 64 + (-1#64)).setWidth 32).setWidth 64).setWidth 32 = x - 1 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_sub,
    show (-1#64).toNat = 18446744073709551615 by rfl,show (1 : BitVec 32).toNat = 1 by rfl]
  have := x.isLt
  omega

theorem creditPath (h : At s 0x4ac0)
    (r : DataReadable s (gpr s 5 + (-52#64)) 4) (bound : (budget s).toNat ≤ allowance) :
    ∃ t, ProtectedPath s t (if 0 < (dword s 2).toNat ∧ (dword s 2).toNat ≤ (budget s).toNat then
        0x4ad1 else 0x4bf6) ∧ dword t 12 = dword s 2 ∧ Keep s t [1,12] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4ac0 h.wide) 0x4ac3 12
    ((dword s 2).setWidth 64) (pinned4ac0 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4ac3 h.wide) 0x4ac8 1
    (((gpr a 12 + (-1#64)).setWidth 32).setWidth 64) (pinned4ac3 h.wide) pa.ip rfl rfl
  have bp : gpr b 5 = gpr s 5 := by rw [gb,ga]; rfl
  have same : budget b = budget s := by rw [budget,budget,bp,pb.mem]
  have rd : DataReadable b (gpr b 5 + (-52#64)) 4 := by rw [bp]; exact r.of_external_eq pb.mem
  obtain ⟨c,pc,gc,f⟩ := pb.plain (op := op4ac8 h.wide) 0x4acb
    (pinned4ac8 h.wide) ⟨pb.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op4acb h.wide) 0x4bf6 0x4ad1 3
    (pinned4acb h.wide) pc.ip rfl rfl
  have flags : CoreTransfer.status c = cmpSpec (dword b 1) (budget b) := sameFlags f.flags
  have x : dword b 1 = dword s 2 - 1 := by rw [dword,gb,ga]; exact adjust _
  rw [CoreTransfer.cond,condHolds_3,flags,Refine.cmpSpec_CF,x,same] at pt
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,Main.credit _ _ bound] at pt
  refine ⟨t,pt,?_,?_⟩
  · rw [dword,gt,gc,gb,ga]
    change ((dword s 2).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
