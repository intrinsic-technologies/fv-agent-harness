import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.ServiceElfOpsHttp
import Harness.Spec.Service.Http

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

theorem bodyTest (x : BitVec 32) :
    (x - 0x400001).toNat < 0xffc00000 ↔ x.toNat = 0 ∨ bodyMax < x.toNat := by
  rw [BitVec.toNat_sub, show (0x400001 : BitVec 32).toNat = 4194305 by rfl]
  have := x.isLt
  unfold bodyMax
  omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s : X86.State σ}

def keyLen (s : X86.State σ) : BitVec 32 := memLoad s.external (gpr s 7 + 8) 32

private theorem nonempty (h : At s 0x1a96) (r : DataReadable s (gpr s 7 + 8) 4) :
    ∃ u, Path s u (if (keyLen s).toNat = 0 then 0x1b97 else 0x1aa3) ∧
      gpr u = setReg (setReg (gpr s) 0 ((keyLen s).setWidth 64)) 3 0 := by
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op1a96 h.wide) 0x1a99 0 ((keyLen s).setWidth 64)
    (pinned1a96 h.wide) ⟨h.ip,r⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1a99 h.wide) 0x1a9b 3
    ((dword a 3 ^^^ dword a 3).setWidth 64) (pinned1a99 h.wide) pa.ip rfl rfl
  rw [BitVec.xor_self] at gb
  obtain ⟨c,pc,gc,e⟩ := pb.plain (op := op1a9b h.wide) 0x1a9d
    (pinned1a9b h.wide) pb.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pc.branch (op := op1a9d h.wide) 0x1b97 0x1aa3 4
    (pinned1a9d h.wide) pc.ip rfl rfl
  have eax : dword b 0 = keyLen s := by
    rw [dword,gb,ga]
    change ((keyLen s).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have z : (CoreTransfer.status c).ZF = ((dword b 0 &&& dword b 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,eax] at pu
  have guard : (keyLen s == 0) = true ↔ (keyLen s).toNat = 0 := by
    rw [beq_iff_eq,← BitVec.toNat_inj]
    rfl
  simp only [guard] at pu
  exact ⟨u,pu,by rw [gu,gc,gb,ga]; rfl⟩

def saveArgs (s : X86.State σ) :=
  let g := setReg (gpr s) 14 (gpr s 1)
  let g := setReg g 12 ((dword s 2).setWidth 64)
  setReg g 1 ((dword s 2 - 0x400001).setWidth 64)

private theorem bodyGuard (h : At s 0x1aa3) :
    ∃ u, Path s u (if (dword s 2).toNat = 0 ∨ bodyMax < (dword s 2).toNat then
      0x1b97 else 0x1abd) ∧ gpr u = saveArgs s := by
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op1aa3 h.wide) 0x1aa6 14 (gpr s 1)
    (pinned1aa3 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1aa6 h.wide) 0x1aa9 12 ((dword a 2).setWidth 64)
    (pinned1aa6 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1aa9 h.wide) 0x1ab1 1
    (((gpr b 12 + (-0x400001#64)).setWidth 32).setWidth 64) (pinned1aa9 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1ab1 h.wide) 0x1ab7
    (pinned1ab1 h.wide) pc.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pd.branch (op := op1ab7 h.wide) 0x1b97 0x1abd 2
    (pinned1ab7 h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 1) 0xffc00000 := sameFlags e.flags
  have w : dword a 2 = dword s 2 := by rw [dword,ga]; rfl
  have sum : (gpr b 12 + (-0x400001#64)).setWidth 32 = dword s 2 - 0x400001 := by
    rw [gb,w]
    change ((dword s 2).setWidth 64 + (-0x400001#64)).setWidth 32 = _
    rw [BitVec.setWidth_add _ _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq,BitVec.sub_eq_add_neg]
    rfl
  have ecx : dword c 1 = dword s 2 - 0x400001 := by
    rw [dword,gc,sum]
    change ((dword s 2 - 0x400001).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,ecx] at pu
  simp only [decide_eq_true_eq] at pu
  change Path s u (if (dword s 2 - 0x400001).toNat < 0xffc00000 then _ else _) at pu
  simp only [bodyTest] at pu
  exact ⟨u,pu,by rw [gu,gd,gc,sum,gb,w,ga]; rfl⟩

private theorem keyGuard (h : At s 0x1abd) :
    ∃ u, Path s u (if (dword s 0).toNat ≤ 1024 then 0x1ac8 else 0x1b97) ∧
      gpr u = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := h.start.plain (op := op1abd h.wide) 0x1ac2
    (pinned1abd h.wide) h.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pa.branch (op := op1ac2 h.wide) 0x1b97 0x1ac8 7
    (pinned1ac2 h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (dword s 0) 0x400 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq] at pu
  change Path s u (if !decide ((dword s 0).toNat ≤ 1024) then _ else _) at pu
  refine ⟨u,?_,gu.trans ga⟩
  by_cases bound : (dword s 0).toNat ≤ 1024
  · rw [decide_eq_true bound] at pu
    rw [ite_eq_left bound]
    exact pu
  · rw [decide_eq_false bound] at pu
    rw [ite_eq_right bound]
    exact pu

def accepted (s : X86.State σ) : Bool := lengths (keyLen s).toNat (dword s 2).toNat

structure Guarded (s t : X86.State σ) : Prop where
  path : Path s t (if accepted s then 0x1ac8 else 0x1b97)
  rsp : stackPtr t = stackPtr s
  rbp : gpr t 5 = gpr s 5
  zero : gpr t 3 = 0
  args : accepted s = true →
    gpr t 7 = gpr s 7 ∧ gpr t 6 = gpr s 6 ∧
      gpr t 12 = (dword s 2).setWidth 64 ∧ gpr t 14 = gpr s 1

theorem postGuard (h : At s 0x1a96) (r : DataReadable s (gpr s 7 + 8) 4) :
    ∃ t, Guarded s t := by
  have yes : accepted s = true ↔ 0 < (keyLen s).toNat ∧ (keyLen s).toNat ≤ 1024 ∧
      0 < (dword s 2).toNat ∧ (dword s 2).toNat ≤ bodyMax := by
    simp only [accepted,lengths,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  obtain ⟨a,pa,ga⟩ := nonempty h r
  split at pa
  · rename_i empty
    have bad : ¬accepted s = true := by rw [yes]; omega
    refine ⟨a,by rw [ite_eq_right bad]; exact pa,?_,?_,?_,fun ok => (bad ok).elim⟩
    all_goals first | change gpr a 4 = gpr s 4; rw [ga]; rfl | rw [ga]; rfl
  rename_i key
  obtain ⟨b,pb,gb⟩ := bodyGuard pa.toAt
  have word : dword a 2 = dword s 2 := by rw [dword,ga]; rfl
  rw [word] at pb
  have ebx : gpr b 3 = 0 := by rw [gb,saveArgs,ga]; rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,saveArgs,ga]; rfl
  have bp : gpr b 5 = gpr s 5 := by rw [gb,saveArgs,ga]; rfl
  split at pb
  · have bad : ¬accepted s = true := by rw [yes]; omega
    exact ⟨b,by rw [ite_eq_right bad]; exact pa.join pb,sp,bp,ebx,fun ok => (bad ok).elim⟩
  obtain ⟨t,pt,gt⟩ := keyGuard pb.toAt
  have eax : dword b 0 = keyLen s := by
    rw [dword,gb,saveArgs,ga]
    change ((keyLen s).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  rw [eax] at pt
  have keyOk : (keyLen s).toNat ≤ 1024 ↔ accepted s = true := by rw [yes]; omega
  simp only [keyOk] at pt
  refine ⟨t,(pa.join pb).join pt,(congrFun gt 4).trans sp,(congrFun gt 5).trans bp,
    (congrFun gt 3).trans ebx,fun _ => ?_⟩
  rw [gt,gb,saveArgs,word,ga]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
