import Harness.Proofs.ProcessToolsMainExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (preludeCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def readCode (body : Bool) : Region := if body then ToolsElf.inputCode else preludeCode

def readPC (body : Bool) (head payload : Nat) : Nat := if body then payload else head

variable {s t origin : CPU} {body : Bool}

private theorem signedPositive (x : Word) :
    (!((x == 0) || x.msb)) = decide (0 < x.toInt) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne,ne_eq,
    ← BitVec.toInt_inj,show (0 : Word).toInt = (0 : Int) by rfl,
    decide_eq_false_iff_not,decide_eq_true_eq]
  omega

private theorem positive (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xaa 0x13b)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xad 0x13e) ∧
      gpr t = gpr s ∧ cond t 15 = decide (0 < (gpr s 0).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xad 0x13e)
    (test_r64_r64_effect_step (pcAt (readPC body 0xaa 0x13b)) 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact (pcAt (readPC body 0xaa 0x13b)) 0x48 0xc0 (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
  have sign : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
  have ov : (CoreTransfer.status t).OF = false := e.flags.2.2.2.2.2
  rw [CoreTransfer.cond,condHolds_15,z,sign,ov,BitVec.and_self,← signedPositive]
  simp

private theorem savePositive
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xad 0x13e)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xb1 0x142) ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (if cond s 15 then 1 else 0) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xb1 0x142)
    (X86Proofs.Lift.StepEffect.atFlags fun c => setcc_r8_rex_effect_step
      (pcAt (readPC body 0xad 0x13e)) 15 0x40 (by decide) 0xc6 (by decide) c)
    (X86Proofs.Lift.StepExact.atFlags fun c => setcc_r8_rex_effect_exact
      (pcAt (readPC body 0xad 0x13e)) 15 0x40 (by decide) 0xc6 (by decide) c)
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem bounded (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xb1 0x142)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xb4 0x145) ∧
      gpr t = gpr s ∧ cond t 14 = decide ((gpr s 0).toInt ≤ (gpr s 2).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xb4 0x145)
    (cmp_r64_r64_effect_step (pcAt (readPC body 0xb1 0x142)) 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact (pcAt (readPC body 0xb1 0x142)) 0x48 0xd0 (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]

private theorem saveBound
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xb4 0x145)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xb7 0x148) ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 14 then 1 else 0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xb7 0x148)
    (X86Proofs.Lift.StepEffect.atFlags fun c => setcc_r8_effect_step
      (pcAt (readPC body 0xb4 0x145)) 14 0xc1 (by decide) (by decide) c)
    (X86Proofs.Lift.StepExact.atFlags fun c => setcc_r8_effect_exact
      (pcAt (readPC body 0xb4 0x145)) 14 0xc1 (by decide) (by decide) c)
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem combine
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xb7 0x148)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xba 0x14b) ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (octet s 1 &&& octet s 6) (gpr s 1)) ∧
      cond t 5 = !((octet s 1 &&& octet s 6) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xba 0x14b)
    (and_r8_r8_rex_effect_step (pcAt (readPC body 0xb7 0x148)) 0x40 0xf1 (by decide) (by decide))
    (and_r8_r8_rex_effect_exact (pcAt (readPC body 0xb7 0x148)) 0x40 0xf1 (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z]

private theorem choose
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xba 0x14b)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t
      (if cond s 5 then readPC body 0x70 0x110 else readPC body 0xbc 0x14d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h
    (if cond s 5 then readPC body 0x70 0x110 else readPC body 0xbc 0x14d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = pcAt (readPC body 0xba 0x14b))
      (jcc_rel8_effect_step (pcAt (readPC body 0xba 0x14b)) 5 (if body then 0xc3 else 0xb4))
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by cases body <;> decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = pcAt (readPC body 0xba 0x14b))
      (jcc_rel8_effect_exact (pcAt (readPC body 0xba 0x14b)) 5 (if body then 0xc3 else 0xb4))
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by cases body <;> decide) h.wide⟩))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by
      cases body
      · change (if cond s 5 then pcAt 0x70 else pcAt 0xbc) = _
        cases cond s 5 <;> rfl
      · change (if cond s 5 then pcAt 0x110 else pcAt 0x14d) = _
        cases cond s 5 <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> split <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem both (x y : Int) :
    (((if decide (x ≤ y) then 1 else 0) &&& (if decide (0 < x) then 1 else 0)) : BitVec 8)
      = if 0 < x ∧ x ≤ y then 1 else 0 := by
  by_cases a : x ≤ y <;> by_cases b : 0 < x <;> simp [a,b]

theorem readTest (h : Binary.Site (readCode body) s (readPC body 0xaa 0x13b)) :
    ∃ t, ToolsTrace.Cursor (readCode body) s t
      (if 0 < (gpr s 0).toInt ∧ (gpr s 0).toInt ≤ (gpr s 2).toInt
        then readPC body 0x70 0x110 else readPC body 0xbc 0x14d) ∧
      octet t 1 = (if 0 < (gpr s 0).toInt ∧ (gpr s 0).toInt ≤ (gpr s 2).toInt then 1 else 0) ∧
      Keep s t [1,6] := by
  obtain ⟨a,p,ga,sa⟩ := positive h.tracked
  obtain ⟨b,q,gb⟩ := savePositive p
  obtain ⟨c,r,gc,sc⟩ := bounded q
  obtain ⟨d,k,gd⟩ := saveBound r
  obtain ⟨e,v,ge,se⟩ := combine k
  obtain ⟨t,w,gt⟩ := choose v
  have ax : gpr b 0 = gpr s 0 := by rw [gb,ga]; rfl
  have dx : gpr b 2 = gpr s 2 := by rw [gb,ga]; rfl
  have l : octet d 1 = (if decide ((gpr s 0).toInt ≤ (gpr s 2).toInt) then 1 else 0) := by
    rw [octet,gd,sc,ax,dx]
    exact setWidth_mergeGPR8 _ _
  have m : octet d 6 = (if decide (0 < (gpr s 0).toInt) then 1 else 0) := by
    rw [octet,gd,gc,gb,sa]
    exact setWidth_mergeGPR8 _ _
  have value : octet t 1 = octet d 1 &&& octet d 6 := by
    rw [octet,gt,ge]
    exact setWidth_mergeGPR8 _ _
  rw [l,m,both] at value
  have decision : cond e 5 = true ↔
      0 < (gpr s 0).toInt ∧ (gpr s 0).toInt ≤ (gpr s 2).toInt := by
    rw [se,l,m,both]
    split
    · exact iff_of_true (by decide) (by assumption)
    · exact iff_of_false (by decide) (by assumption)
  simp only [decision] at w
  refine ⟨t,w,value,?_⟩
  intro j ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  rw [gt,ge,setReg,ite_eq_right ne.1,gd,setReg,ite_eq_right ne.1,gc,gb,setReg,
    ite_eq_right ne.2,ga]

end JobChannel.HTTPS.Agent.ProcessTools.Main
