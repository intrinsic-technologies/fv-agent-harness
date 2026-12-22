import Harness.Proofs.HighLinesDigit
import Harness.Proofs.HighLinesLimit
import Harness.Proofs.ServiceHttpNumber

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath ProtectedWalk CertStep CertWalk SafeReturn)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte byteEq)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {x : UInt8} {xs : Bytes} {n r i j : Nat} {ans : Option Nat}

structure NumberPath (s t : X86.State σ) (i : Nat) : Prop extends ProtectedPath s t i where
  fixed : ∀ j ∈ ([3,4,5,13] : List Reg), gpr t j = gpr s j

theorem NumberPath.rsp (h : NumberPath s t i) : stackPtr t = stackPtr s :=
  h.fixed 4 (by decide)

theorem NumberPath.join (p : NumberPath s t i) (q : NumberPath t u j) : NumberPath s u j :=
  ⟨p.toProtectedPath.join q.toProtectedPath,fun j h => (q.fixed j h).trans (p.fixed j h)⟩

theorem numberStep (p : ProtectedPath s t i) {changed : List Reg} (k : Keep s t changed)
    (ok : ∀ j ∈ ([3,4,5,13] : List Reg), j ∉ changed := by decide) :
    NumberPath s t i := ⟨p,fun j h => k j (ok j h)⟩

def NumberResult (s : X86.State σ) : Option Nat → Prop
  | none => ∃ t, NumberPath s t 0x2339 ∧ dword t 12 = 0
  | some n => ∃ t, NumberPath s t 0x232c ∧ (dword t 6).toNat = n ∧ n ≤ bodyMax

theorem NumberPath.result (p : NumberPath s t i) (q : NumberResult t ans) : NumberResult s ans := by
  cases ans <;> obtain ⟨u,last,res⟩ := q <;> exact ⟨u,p.join last,res⟩

variable [DataModel σ]

theorem sizeNext (h : At s 0x231c) (src : CStringAt s (gpr s 15) xs) :
    ∃ t, ProtectedPath s t (if xs.headD 0 = 0 then 0x2328 else 0x22dd) ∧
      Keep s t [0,7,15] ∧ octet t 0 = (xs.headD 0).toBitVec ∧
      gpr t 15 = gpr s 15 + 1 ∧ dword t 7 = dword s 6 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op231c h.wide) 0x231f 0
    (mergeGPR 8 (memLoad s.external (gpr s 15 + 0) 8) (gpr s 0))
    (pinned231c h.wide) ⟨h.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op231f h.wide) 0x2322 15
    (gpr a 15 + 1) (pinned231f h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2322 h.wide) 0x2324 7
    ((dword b 6).setWidth 64) (pinned2322 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op2324 h.wide) 0x2326
    (pinned2324 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op2326 h.wide) 0x22dd 0x2328 5
    (pinned2326 h.wide) pd.ip rfl rfl
  have byte : octet c 0 = (xs.headD 0).toBitVec := by
    rw [octet,gc,gb,ga,(cByte src).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 0 &&& octet c 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have pc' : (if !decide (xs.headD 0 = 0) then 0x22dd else 0x2328 : Nat) =
      (if xs.headD 0 = 0 then 0x2328 else 0x22dd) := by simp
  rw [pc'] at pt
  have esi : dword b 6 = dword s 6 := by rw [dword,gb,ga]; rfl
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,
    by rw [gt,gd,gc,gb,ga]; rfl,by rw [dword,gt,gd,gc,esi]; exact low32 _⟩
  intro j off
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
  rw [gt,gd,gc,gb,ga]
  simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]

theorem sizeDigit (h : DigitInput s x xs r n) :
    if digitValue x ≥ r ∨ n > (bodyMax - digitValue x) / r then NumberResult s none
    else ∃ t, NumberPath s t 0x231c ∧ dword t 1 = 16 ∧ (dword t 14).toNat = r ∧
      dword t 12 = 0 ∧ CStringAt t (gpr t 15) xs ∧
      (dword t 6).toNat = n*r+digitValue x ∧ n*r+digitValue x ≤ bodyMax := by
  obtain ⟨a,pa,ka,d⟩ := radixGuard h.pc h.byte h.ecx
  rw [h.radix] at pa
  by_cases bad : digitValue x ≥ r
  · rw [ite_eq_left (Or.inl bad)]
    rw [ite_eq_left bad] at pa
    obtain ⟨t,pt,gt⟩ := pa.edit (op := op2336 h.pc.wide) 0x2339 12
      ((dword a 12 ^^^ dword a 12).setWidth 64) (pinned2336 h.pc.wide) pa.ip rfl rfl
    refine ⟨t,⟨pt,?_⟩,by rw [dword,gt,BitVec.xor_self]; rfl⟩
    intro j hj
    have free := (show ∀ j ∈ ([3,4,5,13] : List Reg), j ≠ 12 ∧
      j ∉ ([0,2,6] : List Reg) by decide) j hj
    rw [gt,setReg,ite_eq_right free.1,ka j free.2]
  rw [ite_eq_right bad] at pa
  have small := Nat.le_trans (digitBound x) (by decide : 16 ≤ bodyMax)
  have ar : (dword a 14).toNat = r := by rw [ka.dword 14 (by decide),h.radix]
  have an : (dword a 7).toNat = n := by rw [ka.dword 7 (by decide),h.num]
  obtain ⟨b,pb,kb⟩ := limitGuard pa.toAt h.pos ar an d small
  by_cases big : n > (bodyMax - digitValue x) / r
  · rw [ite_eq_left (Or.inr big)]
    rw [ite_eq_left big] at pb
    exact ⟨b,(numberStep pa ka).join (numberStep pb kb),
      by rw [kb.dword 12 (by decide),ka.dword 12 (by decide),h.fail]⟩
  rw [ite_eq_right (not_or.mpr ⟨bad,big⟩)]
  rw [ite_eq_right big] at pb
  obtain ⟨t,pt,kt,result,fit⟩ := accumulate pb.toAt h.pos
    (by rw [kb.dword 14 (by decide)]; exact ar)
    (by rw [kb.dword 7 (by decide)]; exact an)
    (by rw [kb.dword 6 (by decide)]; exact d) small (Nat.le_of_not_gt big)
  have path := ((numberStep pa ka).join (numberStep pb kb)).join (numberStep pt kt)
  refine ⟨t,path,?_,?_,?_,?_,result,fit⟩
  · rw [kt.dword 1 (by decide),kb.dword 1 (by decide),ka.dword 1 (by decide),h.ecx]
  · rw [kt.dword 14 (by decide),kb.dword 14 (by decide),ar]
  · rw [kt.dword 12 (by decide),kb.dword 12 (by decide),ka.dword 12 (by decide),h.fail]
  · rw [kt 15 (by decide),kb 15 (by decide),ka 15 (by decide)]; exact cMove h.src path.mem

variable [StackModel σ]

theorem sizeDigits (h : DigitInput s x xs r n) : NumberResult s (sizeLoop r n (x::xs)) := by
  induction xs generalizing s x n
  all_goals
    have step := sizeDigit h
    rw [sizeLoop]
    split at step
    case isTrue bad => rw [ite_eq_left bad]; exact step
    rename_i valid
    rw [ite_eq_right valid]
    obtain ⟨a,pa,ecx,radix,zero,src,num,bound⟩ := step
    obtain ⟨b,pb,kb,byte,pos,value⟩ := sizeNext pa.toAt src
    have path := pa.join (numberStep pb kb)
    first
    | have here : At b 0x2328 := pb.toAt
      obtain ⟨c,pc,gc,_⟩ := (ProtectedPath.start here).plain (op := op2328 here.wide) 0x232c
        (pinned2328 here.wide) here.ip rfl rfl
      exact ⟨c,path.join ⟨pc,fun j _ => congrFun gc j⟩,by
        have same : dword c 6 = dword b 6 := by rw [dword,gc]; rfl
        rw [same,kb.dword 6 (by decide),num],bound⟩
    | rename_i y ys ih
      have nz : y ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,ite_eq_right nz] at pb
      apply path.result
      apply ih
      exact ⟨pb.toAt,h.pos,(kb.dword _ (by decide)).trans ecx,
        by rw [kb.dword 14 (by decide),radix],by rw [value,num],
        (kb.dword _ (by decide)).trans zero,byte,by rw [pos]; exact cNext src pb.mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
