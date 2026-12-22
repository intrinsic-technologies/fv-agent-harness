import Harness.Proofs.ProcessToolsMainHeader
import Harness.Proofs.ProcessToolsMainReadStop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word natWord natWord32 widen32 shrink32 ReplyHead)
open ToolsShared ToolsArgs
open ToolsElf (preludeCode preludeFound headerAddr afterHeader sizeCheck)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s origin : CPU}

private theorem ate4 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0xe4)
    (read : DataReadable s (gpr s 5 + (-0x2d#64)) 1) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0xe8 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((memLoad s.external (gpr s 5 + (-0x2d#64)) 8).toNat ≤ 0x6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe8
    (cmp_m8_imm8_effect_step_data 0x1000000e4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide) 0x6)
    (cmp_m8_imm8_effect_exact_data 0x1000000e4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide) 0x6)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-0x2d#64)) 8) 0x6 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem ate8 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0xe8) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t (if cond s 7 then 0x50 else 0xee) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x50 else 0xee)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000e8) (jcc_rel32_effect_step 0x1000000e8 7 0xffffff62) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000e8) (jcc_rel32_effect_exact 0x1000000e8 7 0xffffff62) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x50 else pcAt 0xee) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem atee (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0xee)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0xf2 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf2
    (mov_r32_m32_effect_step_data 0x1000000ee 0x44 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000000ee 0x44 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem atf2 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0xf2) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0xf9 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 15 + (-0x10001#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf9
    (lea_r32_rex_effect_step 0x1000000f2 0x41 (by decide) 1 (.base 15 (.d32 0xfffeffff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000000f2 0x41 (by decide) 1 (.base 15 (.d32 0xfffeffff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem atf9 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0xf9) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0xfe ∧
      gpr t = setReg (gpr s) 0 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfe
    (mov_r32_imm32_effect_step 0x1000000f9 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000000f9 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem atfe (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0xfe) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x104 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 1).toNat < 0xffff0000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x104
    (cmp_r32_imm32_effect_step 0x1000000fe 0xf9 0xffff0000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000000fe 0xf9 0xffff0000 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) 0xffff0000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem at104 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x104) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t (if cond s 2 then 0x55 else 0x10a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x55 else 0x10a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000104) (jcc_rel32_effect_step 0x100000104 2 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000104) (jcc_rel32_effect_exact 0x100000104 2 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x55 else pcAt 0x10a) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem validate (p : Binary.Site ToolsElf.inputCode s 0xe4)
    (r : ReplyHead) (src : Resident s.external (headerAddr s) r.bytes)
    (first : DataReadable s (headerAddr s) 1)
    (rest : DataReadable s (bump (headerAddr s) 1) 4) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t (afterHeader r) ∧
      Keep s t [0,1,15] ∧ (r.tag < 7 → gpr t 15 = word r.size ∧ gpr t 0 = 1) := by
  obtain ⟨tag,len⟩ := r.decode src
  have addr : bump (headerAddr s) 1 = gpr s 5 + (-0x2c#64) := by
    rw [bump,headerAddr,BitVec.add_assoc]; rfl
  rw [addr] at len rest
  obtain ⟨a,pa,ea,flag⟩ := ate4 p.tracked first
  obtain ⟨b,pb,eb⟩ := ate8 pa
  unfold headerAddr at tag
  rw [flag,tag] at pb
  have cmp : (!(decide (r.tag.toBitVec.toNat ≤ 6))) = true ↔ ¬ r.tag < 7 := by
    change (!decide (r.tag.toNat ≤ 6)) = true ↔ ¬ r.tag.toNat < 7
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  simp only [cmp,ite_not] at pb
  unfold afterHeader
  by_cases valid : r.tag < 7
  · rw [ite_eq_left valid] at pb ⊢
    obtain ⟨c,pc,ec⟩ := atee pb (by rw [eb,ea]; exact rest.of_external_eq pb.mem)
    rw [eb,ea,pb.mem,len,widen32 r.small] at ec
    obtain ⟨d,pd,ed⟩ := atf2 pc
    obtain ⟨e,pe,ee⟩ := atf9 pd
    obtain ⟨f,pf,ef,bound⟩ := atfe pe
    obtain ⟨t,pt,et⟩ := at104 pf
    have low : dword e 1 = (word r.size + (-0x10001#64)).setWidth 32 := by
      rw [dword,ee,ed,ec]
      change (((word r.size + (-0x10001#64)).setWidth 32).setWidth 64).setWidth 32 = _
      simp
    simp only [bound,low,decide_eq_true_eq,sizeCheck r.small,ite_not] at pt
    refine ⟨t,pt,?_,fun _ => ?_⟩
    · intro j ne
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
      simp only [et,ef,ee,ed,ec,setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2]
    rw [et,ef,ee,ed,ec]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right valid] at pb ⊢
    exact ⟨b,pb,fun j _ => congrFun (eb.trans ea) j,fun v => (valid v).elim⟩

theorem payloadStart (site : Binary.Site ToolsElf.inputCode s 0x10a) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t 0x117 ∧
      gpr t = setReg (gpr s) 8 0 := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x10d
    (xor_r32_r32_rex_effect_step 0x10000010a 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000010a 0x45 0xc0 (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
    refine written (t := a) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨t,q,f⟩ := ToolsTrace.exec p 0x117
    (jmp_rel8_effect_step_data 0x10000010d 0x8 (Nat.lt_of_lt_of_le (by decide) p.wide))
    (jmp_rel8_effect_exact_data 0x10000010d 0x8 (Nat.lt_of_lt_of_le (by decide) p.wide))
    p.rip rfl rfl rfl rfl
  have gt : gpr t = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  rw [BitVec.xor_self] at ga
  exact ⟨t,q,gt.trans ga⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
