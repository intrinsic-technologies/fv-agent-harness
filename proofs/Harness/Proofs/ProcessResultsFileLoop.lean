import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

def inputArray : Word := 0x100040350

private theorem at1d87 (h : ToolsTrace.Cursor readEntryCode origin s 0x1d87) :
    ∃ t, ToolsTrace.Cursor readEntryCode origin t 0x1d8e ∧
      gpr t = setReg (gpr s) 7 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d8e
    (lea_r64_effect_step 0x100001d87 0x48 (by decide) 7 (.rip 0x2a342) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d87 0x48 (by decide) 7 (.rip 0x2a342) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1d8e (h : ToolsTrace.Cursor readEntryCode origin s 0x1d8e) :
    ∃ t, ToolsTrace.Cursor readEntryCode origin t 0x1d91 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d91
    (xor_r32_r32_rex_effect_step 0x100001d8e 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001d8e 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem at1d91 (h : ToolsTrace.Cursor readEntryCode origin s 0x1d91) :
    ∃ t, ToolsTrace.Cursor readEntryCode origin t 0x1d96 ∧
      gpr t = setReg (gpr s) 0 (0x4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d96
    (mov_r32_imm32_effect_step 0x100001d91 0xb8 (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100001d91 0xb8 (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1d96 (h : ToolsTrace.Cursor readEntryCode origin s 0x1d96) :
    ∃ t, ToolsTrace.Cursor readEntryCode origin t 0x1d98 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d98
    (xor_r32_r32_effect_step 0x100001d96 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x100001d96 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem at1d98 (h : ToolsTrace.Cursor readEntryCode origin s 0x1d98) :
    ∃ t, ToolsTrace.Cursor readEntryCode origin t 0x1d9a ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d9a
    (xor_r32_r32_effect_step 0x100001d98 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001d98 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem readOpen (p : Binary.Site readEntryCode s 0x1d87) :
    ∃ t, ToolsTrace.Cursor readEntryCode s t 0x1d9a ∧
      gpr t 0 = 4 ∧
      gpr t 7 = 0x10002c0d0 ∧
      gpr t 6 = 0 ∧
      gpr t 2 = 0 ∧ gpr t 15 = 0 ∧ gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at1d87 p.tracked
  obtain ⟨b,pb,eb⟩ := at1d8e pa
  obtain ⟨c,pc,ec⟩ := at1d91 pb
  obtain ⟨d,pd,ed⟩ := at1d96 pc
  obtain ⟨e,pe,ee⟩ := at1d98 pd
  refine ⟨e,pe,?_⟩
  simp only [dword,ee,ed,ec,eb,ea,setReg,BitVec.xor_self]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem pc1e09 (h : ToolsTrace.Cursor body1d87 origin s 0x1e09) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e0c ∧
      gpr t = setReg (gpr s) 13 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e0c
    (mov_r64_r64_effect_step 0x100001e09 0x49 0xc5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e09 0x49 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 13) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e0c (h : ToolsTrace.Cursor body1d87 origin s 0x1e0c) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e0f ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 0).msb ∧ cond t 4 = (gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e0f
    (test_r64_r64_effect_step 0x100001e0c 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001e0c 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  constructor
  · have z : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]
  · have z : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc1e0f (h : ToolsTrace.Cursor body1d87 origin s 0x1e0f) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t (if cond s 8 then 0x1dc0 else 0x1e11) ∧
      gpr t = gpr s ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1dc0 else 0x1e11)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e0f) (jcc_rel8_effect_step 0x100001e0f 8 0xaf) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e0f) (jcc_rel8_effect_exact 0x100001e0f 8 0xaf) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1dc0 else pcAt 0x1e11) = _
                          cases cond s 8 <;> rfl)
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
  rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem pc1e11 (h : ToolsTrace.Cursor body1d87 origin s 0x1e11) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e17 ∧
      gpr t = setReg (gpr s) 15 (2) ∧ cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e17
    (mov_r32_imm32_rex_effect_step 0x100001e11 0x41 0xbf (by decide) (by decide) 0x2)
    (mov_r32_imm32_rex_effect_exact 0x100001e11 0x41 0xbf (by decide) (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl),?_⟩
  have f : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
  rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem pc1e17 (h : ToolsTrace.Cursor body1d87 origin s 0x1e17) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t (if cond s 4 then 0x1df1 else 0x1e19) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1df1 else 0x1e19)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e17) (jcc_rel8_effect_step 0x100001e17 4 0xd8) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e17) (jcc_rel8_effect_exact 0x100001e17 4 0xd8) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1df1 else pcAt 0x1e19) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem readBranch (h : Binary.Site body1d87 s 0x1e09) (nonneg : (gpr s 0).msb = false) :
    ∃ t, ToolsTrace.Cursor body1d87 s t (if gpr s 0 = 0 then 0x1df1 else 0x1e19) ∧
      gpr t = setReg (setReg (gpr s) 13 (gpr s 0)) 15 2 := by
  obtain ⟨a,pa,ea⟩ := pc1e09 h.tracked
  obtain ⟨b,pb,eb,sf,zf⟩ := pc1e0c pa
  obtain ⟨c,pc,ec,zc⟩ := pc1e0f pb
  have val : gpr a 0 = gpr s 0 := by rw [ea]; rfl
  rw [sf,val,nonneg,ite_eq_right (by decide : false ≠ true)] at pc
  obtain ⟨d,pd,ed,zd⟩ := pc1e11 pc
  obtain ⟨t,pt,et⟩ := pc1e17 pd
  simp only [zd,zc,zf,val,beq_iff_eq] at pt
  exact ⟨t,pt,by rw [et,ed,ec,eb,ea]⟩

private theorem at1dc0 (h : ToolsTrace.Cursor body1d87 origin s 0x1dc0) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dc5 ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dc5
    (mov_r32_imm32_effect_step 0x100001dc0 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100001dc0 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1dc5 (h : ToolsTrace.Cursor body1d87 origin s 0x1dc5) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dc8 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dc8
    (mov_r64_r64_effect_step 0x100001dc5 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001dc5 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem closeOnError (h : Binary.Site body1d87 s 0x1e09) (err : (gpr s 0).msb = true) :
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1dc8 ∧ gpr t 0 = 5 ∧ gpr t 7 = gpr s 14 ∧
      gpr t 13 = gpr s 0 ∧ gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := pc1e09 h.tracked
  obtain ⟨b,pb,eb,sf,_⟩ := pc1e0c pa
  obtain ⟨c,pc,ec,_⟩ := pc1e0f pb
  have old : gpr a 0 = gpr s 0 := by rw [ea]; rfl
  rw [sf,old,err] at pc
  obtain ⟨d,pd,ed⟩ := at1dc0 pc
  obtain ⟨t,pt,et⟩ := at1dc5 pd
  refine ⟨t,pt,?_⟩
  rw [et,ed,ec,eb,ea]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem pc1e71 (h : ToolsTrace.Cursor body1d87 origin s 0x1e71) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e74 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e74
    (xor_r32_r32_rex_effect_step 0x100001e71 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001e71 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 15) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e74 (h : ToolsTrace.Cursor body1d87 origin s 0x1e74) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e77 ∧
      gpr t = setReg (gpr s) 8 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e77
    (mov_r64_r64_effect_step 0x100001e74 0x4d 0xe0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e74 0x4d 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e77 (h : ToolsTrace.Cursor body1d87 origin s 0x1e77) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e7a ∧
      gpr t = setReg (gpr s) 12 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e7a
    (mov_r64_r64_effect_step 0x100001e77 0x49 0xdc (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e77 0x49 0xdc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 12) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e7a (h : ToolsTrace.Cursor body1d87 origin s 0x1e7a) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1df1 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1df1
    (jmp_rel32_effect_step_data 0x100001e7a 0xffffff72 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001e7a 0xffffff72 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1df1 (h : ToolsTrace.Cursor body1d87 origin s 0x1df1) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1df4 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1df4
    (test_r32_r32_rex_effect_step 0x100001df1 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100001df1 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc1df4 (h : ToolsTrace.Cursor body1d87 origin s 0x1df4) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t (if cond s 5 then 0x1ed6 else 0x1dfa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1ed6 else 0x1dfa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001df4) (jcc_rel32_effect_step 0x100001df4 5 0xdc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001df4) (jcc_rel32_effect_exact 0x100001df4 5 0xdc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1ed6 else pcAt 0x1dfa) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1dfa (h : ToolsTrace.Cursor body1d87 origin s 0x1dfa) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dff ∧
      gpr t = setReg (gpr s) 2 (8192) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dff
    (mov_r32_imm32_effect_step 0x100001dfa 0xba (by decide) 0x2000)
    (mov_r32_imm32_effect_exact 0x100001dfa 0xba (by decide) 0x2000)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc1dff (h : ToolsTrace.Cursor body1d87 origin s 0x1dff) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e02 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e02
    (mov_r64_r64_effect_step 0x100001dff 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001dff 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e02 (h : ToolsTrace.Cursor body1d87 origin s 0x1e02) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e05 ∧
      gpr t = setReg (gpr s) 6 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e05
    (mov_r64_r64_effect_step 0x100001e02 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e02 0x4c 0xe6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e05 (h : ToolsTrace.Cursor body1d87 origin s 0x1e05) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e07 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e07
    (xor_r32_r32_effect_step 0x100001e05 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001e05 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1ed6 (h : ToolsTrace.Cursor body1e7f origin s 0x1ed6) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1eda ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 15 == 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1eda
    (cmp_r32_imm8_rex_effect_step 0x100001ed6 0x41 0xff 0x2 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100001ed6 0x41 0xff 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 15) 2 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc1eda (h : ToolsTrace.Cursor body1e7f origin s 0x1eda) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t (if cond s 5 then 0x2082 else 0x1ee0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x2082 else 0x1ee0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001eda) (jcc_rel32_effect_step 0x100001eda 5 0x1a2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001eda) (jcc_rel32_effect_exact 0x100001eda 5 0x1a2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2082 else pcAt 0x1ee0) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1ee0 (h : ToolsTrace.Cursor body1e7f origin s 0x1ee0) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ee5 ∧
      gpr t = setReg (gpr s) 0 (5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ee5
    (mov_r32_imm32_effect_step 0x100001ee0 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100001ee0 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1ee5 (h : ToolsTrace.Cursor body1e7f origin s 0x1ee5) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ee8 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ee8
    (mov_r64_r64_effect_step 0x100001ee5 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ee5 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem nextRead (h : Binary.Site body1d87 s 0x1e71) :
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1e07 ∧ gpr t 0 = 0 ∧ gpr t 7 = gpr s 14 ∧
      gpr t 6 = gpr s 3 ∧ gpr t 2 = 8192 ∧ gpr t 8 = gpr s 12 ∧ gpr t 12 = gpr s 3 ∧
      gpr t 14 = gpr s 14 ∧ gpr t 5 = gpr s 5 ∧ stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := pc1e71 h.tracked
  obtain ⟨b,pb,eb⟩ := pc1e74 pa
  obtain ⟨c,pc,ec⟩ := pc1e77 pb
  obtain ⟨d,pd,ed⟩ := pc1e7a pc
  obtain ⟨e,pe,ee,z⟩ := pc1df1 pd
  obtain ⟨f,pf,ef⟩ := pc1df4 pe
  have clear : dword d 15 = 0 := by rw [dword,ed,ec,eb,ea,BitVec.xor_self]; rfl
  rw [z,clear,ite_eq_right (by decide : (!((0 : BitVec 32) == 0)) ≠ true)] at pf
  obtain ⟨g,pg,eg⟩ := pc1dfa pf
  obtain ⟨m,pm,em⟩ := pc1dff pg
  obtain ⟨o,po,eo⟩ := pc1e02 pm
  obtain ⟨t,pt,et⟩ := pc1e05 po
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,BitVec.xor_self,eo,em,eg,ef,ee,ed,ec,eb,ea]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem closeData (h : Binary.Site body1d87 s 0x1df1) (image : Loaded s.external)
    (two : dword s 15 = 2) :
    ∃ t, (∃ c, ToolsTrace.LocalPath body1d87 s c ∧ ToolsTrace.LocalPath body1e7f c t) ∧ Binary.Site body1e7f t 0x1ee8 ∧ t.external = s.external ∧
      gpr t 0 = 5 ∧ gpr t 7 = gpr s 14 ∧ gpr t 8 = gpr s 8 ∧
      gpr t 14 = gpr s 14 ∧ gpr t 5 = gpr s 5 ∧ stackPtr t = stackPtr s := by
  obtain ⟨b,pb,eb,z⟩ := pc1df1 h.tracked
  obtain ⟨c,pc,ec⟩ := pc1df4 pb
  rw [z,two,ite_eq_left (by decide : (!((2 : BitVec 32) == 0)) = true)] at pc
  have live : Loaded c.external := pc.mem.symm ▸ image
  have site : Binary.Site body1e7f c 0x1ed6 := ⟨pc.ready,pc.rip,wide,live.code body1e7fFound⟩
  obtain ⟨d,pd,ed,z'⟩ := pc1ed6 site.tracked
  obtain ⟨g,pg,eg⟩ := pc1eda pd
  have same : dword c 15 = 2 := by rw [dword,ec,eb]; exact two
  rw [z',same,ite_eq_right (by decide : (!((2 : BitVec 32) == 2)) ≠ true)] at pg
  obtain ⟨o,po,eo⟩ := pc1ee0 pg
  obtain ⟨t,pt,et⟩ := pc1ee5 po
  refine ⟨t,⟨c,pc.route,pt.route⟩,pt.toSite,pt.mem.trans pc.mem,?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,eo,eg,ed,ec,eb]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closeOnEof (h : Binary.Site body1d87 s 0x1e09) (image : Loaded s.external)
    (eof : gpr s 0 = 0) :
    ∃ t, (∃ c, ToolsTrace.LocalPath body1d87 s c ∧ ToolsTrace.LocalPath body1e7f c t) ∧ Binary.Site body1e7f t 0x1ee8 ∧ t.external = s.external ∧
      gpr t 0 = 5 ∧ gpr t 7 = gpr s 14 ∧ gpr t 8 = gpr s 8 ∧
      gpr t 14 = gpr s 14 ∧ gpr t 5 = gpr s 5 ∧ stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := readBranch h (by rw [eof]; rfl)
  rw [ite_eq_left eof] at pa
  have live : Loaded a.external := by rw [pa.mem]; exact image
  have two : dword a 15 = 2 := by rw [dword,ea]; rfl
  obtain ⟨t,⟨c,l,r⟩,site,mem,nr,fd,total,save,bp,sp⟩ := closeData pa.toSite live two
  refine ⟨t,⟨c,pa.route.join l,r⟩,site,mem.trans pa.mem,nr,?_,?_,?_,?_,?_⟩
  · rw [fd,ea]; rfl
  · rw [total,ea]; rfl
  · rw [save,ea]; rfl
  · rw [bp,ea]; rfl
  · change gpr t 4 = gpr s 4
    exact sp.trans (by change gpr a 4 = _; rw [ea]; rfl)

theorem closeTruncated (h : Binary.Site body1d87 s 0x1e5a) (image : Loaded s.external)
    (flag : gpr s 15 = 2) :
    ∃ t, (∃ c, ToolsTrace.LocalPath body1d87 s c ∧ ToolsTrace.LocalPath body1e7f c t) ∧
      Binary.Site body1e7f t 0x1ee8 ∧ t.external = s.external ∧
      gpr t 0 = 5 ∧ gpr t 7 = gpr s 14 ∧ gpr t 8 = gpr s 3 ∧
      gpr t 14 = gpr s 14 ∧ gpr t 5 = gpr s 5 ∧ stackPtr t = stackPtr s := by
  obtain ⟨a,pa,wa⟩ := ToolsTrace.exec h.tracked 0x1e5d
    (mov_r64_r64_effect_step 0x100001e5a 0x49 0xd8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e5a 0x49 0xd8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have ea : gpr a = setReg (gpr s) 8 (gpr s 3) :=
    written (t := a) (s := s) (d := 8) wa.writes (fun j ne =>
      wa.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
  obtain ⟨b,pb,wb⟩ := ToolsTrace.exec pa 0x1df1
    (jmp_rel8_effect_step_data 0x100001e5d 0x92 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001e5d 0x92 (Nat.lt_of_lt_of_le (by decide) wide))
    pa.rip rfl rfl rfl rfl
  have eb : gpr b = gpr a :=
    funext fun j => wb.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have live : Loaded b.external := by rw [pb.mem]; exact image
  have two : dword b 15 = 2 := by
    rw [dword,eb,ea]
    change (gpr s 15).setWidth 32 = _
    rw [flag]; rfl
  obtain ⟨t,⟨c,l,r⟩,site,mem,nr,fd,total,save,bp,sp⟩ := closeData pb.toSite live two
  refine ⟨t,⟨c,pb.route.join l,r⟩,site,mem.trans pb.mem,nr,?_,?_,?_,?_,?_⟩
  · rw [fd,eb,ea]; rfl
  · rw [total,eb,ea]; rfl
  · rw [save,eb,ea]; rfl
  · rw [bp,eb,ea]; rfl
  · exact sp.trans (by change gpr b 4 = gpr s 4; rw [eb,ea]; rfl)

theorem pc1d9c (h : ToolsTrace.Cursor body1d87 origin s 0x1d9c) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1d9f ∧
      gpr t = setReg (gpr s) 14 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d9f
    (mov_r64_r64_effect_step 0x100001d9c 0x49 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d9c 0x49 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 14) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)⟩

theorem pc1d9f (h : ToolsTrace.Cursor body1d87 origin s 0x1d9f) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1da2 ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1da2
    (test_r64_r64_effect_step 0x100001d9f 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001d9f 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

theorem pc1da2 (h : ToolsTrace.Cursor body1d87 origin s 0x1da2) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t (if cond s 8 then 0x1ec2 else 0x1da8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1ec2 else 0x1da8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001da2) (jcc_rel32_effect_step 0x100001da2 8 0x11a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001da2) (jcc_rel32_effect_exact 0x100001da2 8 0x11a) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1ec2 else pcAt 0x1da8) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1da8 (h : ToolsTrace.Cursor body1d87 origin s 0x1da8) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dab ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dab
    (xor_r32_r32_rex_effect_step 0x100001da8 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100001da8 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1dab (h : ToolsTrace.Cursor body1d87 origin s 0x1dab) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1db2 ∧
      gpr t = setReg (gpr s) 12 (inputArray) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1db2
    (lea_r64_effect_step 0x100001dab 0x4c (by decide) 4 (.rip 0x3e59e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001dab 0x4c (by decide) 4 (.rip 0x3e59e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 12) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)⟩

private theorem pc1db2 (h : ToolsTrace.Cursor body1d87 origin s 0x1db2) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1dfa ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1dfa
    (jmp_rel8_effect_step_data 0x100001db2 0x46 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001db2 0x46 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem firstRead (h : Binary.Site body1d87 s 0x1d9c) (ok : (gpr s 0).msb = false) :
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1e07 ∧ gpr t 0 = 0 ∧ gpr t 7 = gpr s 0 ∧
      gpr t 6 = inputArray ∧ gpr t 2 = 8192 ∧ gpr t 8 = 0 ∧ gpr t 12 = inputArray ∧
      gpr t 14 = gpr s 0 ∧ gpr t 5 = gpr s 5 ∧ stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := pc1d9c h.tracked
  obtain ⟨b,pb,eb,sign⟩ := pc1d9f pa
  obtain ⟨c,pc,ec⟩ := pc1da2 pb
  have val : gpr a 0 = gpr s 0 := by rw [ea]; rfl
  rw [sign,val,ok,ite_eq_right (by decide : false ≠ true)] at pc
  obtain ⟨d,pd,ed⟩ := pc1da8 pc
  obtain ⟨e,pe,ee⟩ := pc1dab pd
  obtain ⟨f,pf,ef⟩ := pc1db2 pe
  obtain ⟨g,pg,eg⟩ := pc1dfa pf
  obtain ⟨m,pm,em⟩ := pc1dff pg
  obtain ⟨o,po,eo⟩ := pc1e02 pm
  obtain ⟨t,pt,et⟩ := pc1e05 po
  refine ⟨t,pt,?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ gpr t 4 = gpr s 4
  rw [et,BitVec.xor_self,eo,em,eg,ef,ee,ed,BitVec.xor_self,ec,eb,ea]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem readFailureBranch (h : Binary.Site body1d87 s 0x1df1)
    (image : Loaded s.external) (one : dword s 15 = 1) :
    ∃ t, (∃ c, ToolsTrace.LocalPath body1d87 s c ∧ ToolsTrace.LocalPath body1e7f c t) ∧
      Binary.Site body1e7f t 0x2082 ∧ t.external = s.external ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,z⟩ := pc1df1 h.tracked
  obtain ⟨b,pb,eb⟩ := pc1df4 pa
  rw [z,one,ite_eq_left (by decide : (!((1 : BitVec 32) == 0)) = true)] at pb
  have live : Loaded b.external := pb.mem.symm ▸ image
  have site : Binary.Site body1e7f b 0x1ed6 := ⟨pb.ready,pb.rip,wide,live.code body1e7fFound⟩
  obtain ⟨c,pc,ec,z'⟩ := pc1ed6 site.tracked
  obtain ⟨t,pt,et⟩ := pc1eda pc
  have same : dword b 15 = 1 := by rw [dword,eb,ea]; exact one
  rw [z',same,ite_eq_left (by decide : (!((1 : BitVec 32) == 2)) = true)] at pt
  exact ⟨t,⟨b,pb.route,pt.route⟩,pt.toSite,pt.mem.trans pb.mem,
    et.trans (ec.trans (eb.trans ea))⟩

end JobChannel.HTTPS.Agent.ProcessResults
