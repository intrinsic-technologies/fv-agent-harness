import Harness.Proofs.ProcessResultsHeader
import Harness.Proofs.Broker.Decode

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (outputCode outputFound headerAddr)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

def replyBufferAddr : Word := 0x10002c200

private theorem at2aa (h : ToolsTrace.Cursor outputCode origin s 0x2aa) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2b0 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 2).toNat < 0x1000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2b0
    (cmp_r32_imm32_effect_step 0x1000002aa 0xfa 0x1000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x1000002aa 0xfa 0x1000 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 0x1000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem at2b0 (h : ToolsTrace.Cursor outputCode origin s 0x2b0) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2b4 ∧
      gpr t = setReg (gpr s) 2 ((if cond s 3 then dword s 13 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2b4
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000002b0 3 0x41 (by decide) 0xd5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000002b0 3 0x41 (by decide) 0xd5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at2b4 (h : ToolsTrace.Cursor outputCode origin s 0x2b4) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2b7 ∧
      gpr t = setReg (gpr s) 6 ((dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2b7
    (mov_r32_r32_rex_effect_step 0x1000002b4 0x44 0xce (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000002b4 0x44 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at2b7 (h : ToolsTrace.Cursor outputCode origin s 0x2b7) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2ba ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2ba
    (add_r64_r64_effect_step 0x1000002b7 0x4c 0xd6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x1000002b7 0x4c 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem at2ba (h : ToolsTrace.Cursor outputCode origin s 0x2ba) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2bf ∧
      gpr t = setReg (gpr s) 7 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2bf
    (mov_r32_imm32_effect_step 0x1000002ba 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000002ba 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at2bf (h : ToolsTrace.Cursor outputCode origin s 0x2bf) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2c4 ∧
      gpr t = setReg (gpr s) 0 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2c4
    (mov_r32_imm32_effect_step 0x1000002bf 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000002bf 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem writeBodyFrame (p : Binary.Site outputCode s 0x2aa) (cap : gpr s 13 = 4096) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x2c4 ∧
      ToolsElf.Issued t 1 ((dword s 9).setWidth 64 + gpr s 10) (dword s 2).toNat ∧
      gpr t 8 = gpr s 8 ∧
      gpr t 9 = gpr s 9 ∧
      gpr t 10 = gpr s 10 ∧
      gpr t 13 = gpr s 13 ∧
      gpr t 14 = gpr s 14 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea,test⟩ := at2aa p.tracked
  obtain ⟨b,pb,eb⟩ := at2b0 pa
  obtain ⟨c,pc,ec⟩ := at2b4 pb
  obtain ⟨d,pd,ed⟩ := at2b7 pc
  obtain ⟨e,pe,ee⟩ := at2ba pd
  obtain ⟨f,pf,ef⟩ := at2bf pe
  have limit : gpr b 2 = word (min (dword s 2).toNat 4096) := by
    rw [eb,test]
    simp only [dword,ea,cap]
    exact clipWrite (dword s 2)
  refine ⟨f,pf,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ef]; rfl
  · rw [ef,ee]; rfl
  · simp only [dword,ef,ee,ed,ec,eb,ea,setReg]
    rfl
  · rw [ef,ee,ed,ec]
    exact limit
  · rw [pf.rip]
    exact pf.toSite.part [0x0f,0x05] rfl rfl
  all_goals rw [ef,ee,ed,ec,eb,ea]; rfl

private theorem pc25f (h : ToolsTrace.Cursor outputCode origin s 0x25f) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x262 ∧
      gpr t = gpr s ∧ cond t 15 = !((gpr s 0 == 0) || (gpr s 0).msb) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x262
    (test_r64_r64_effect_step 0x10000025f 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000025f 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (gpr s 0 &&& gpr s 0 == 0) := e.flags.2.2.2.1
  have sign : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
  have ov : (CoreTransfer.status t).OF = false := e.flags.2.2.2.2.2
  rw [CoreTransfer.cond,condHolds_15,z,sign,ov,BitVec.and_self]
  simp

private theorem pc262 (h : ToolsTrace.Cursor outputCode origin s 0x262) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x265 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 15 then 1 else 0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x265
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000262 15 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000262 15 0xc1 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem pc265 (h : ToolsTrace.Cursor outputCode origin s 0x265) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x268 ∧
      gpr t = gpr s ∧ cond t 14 = decide ((gpr s 0).toInt ≤ (gpr s 2).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x268
    (cmp_r64_r64_effect_step 0x100000265 0x48 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000265 0x48 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 2) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_14,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]

private theorem pc268 (h : ToolsTrace.Cursor outputCode origin s 0x268) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x26b ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (if cond s 14 then 1 else 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x26b
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000268 14 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000268 14 0xc2 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc26b (h : ToolsTrace.Cursor outputCode origin s 0x26b) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x26d ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 1 &&& octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x26d
    (test_r8_r8_effect_step 0x10000026b 0xd1 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000026b 0xd1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (octet s 1 &&& octet s 2 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z]

private theorem pc26d (h : ToolsTrace.Cursor outputCode origin s 0x26d) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x271 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 4 then dword s 9 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x271
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x10000026d 4 0x41 (by decide) 0xc1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x10000026d 4 0x41 (by decide) 0xc1 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc271 (h : ToolsTrace.Cursor outputCode origin s 0x271) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x274 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 + dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x274
    (add_r32_r32_rex_effect_step 0x100000271 0x44 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000271 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc274 (h : ToolsTrace.Cursor outputCode origin s 0x274) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x276 ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 1 &&& octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x276
    (test_r8_r8_effect_step 0x100000274 0xd1 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000274 0xd1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = (octet s 1 &&& octet s 2 == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z]

private theorem pc276 (h : ToolsTrace.Cursor outputCode origin s 0x276) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 5 then 0x230 else 0x278) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x230 else 0x278)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000276) (jcc_rel8_effect_step 0x100000276 5 0xb8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000276) (jcc_rel8_effect_exact 0x100000276 5 0xb8) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x230 else pcAt 0x278) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem headerSent (h : Binary.Site outputCode s 0x25f) (returned : gpr s 0 = 5)
    (size : gpr s 2 = 5) (offset : gpr s 8 = 0) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ Binary.Site outputCode t 0x287 ∧ t.external = s.external ∧
      gpr t 13 = gpr s 13 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea,fa⟩ := pc25f h.tracked
  obtain ⟨b,pb,eb⟩ := pc262 pa
  obtain ⟨c,pc,ec,fc⟩ := pc265 pb
  obtain ⟨d,pd,ed⟩ := pc268 pc
  obtain ⟨e,pe,ee,fe⟩ := pc26b pd
  obtain ⟨f,pf,ef⟩ := pc26d pe
  obtain ⟨g,pg,eg⟩ := pc271 pf
  obtain ⟨i,pi,ei,fi⟩ := pc274 pg
  obtain ⟨j,pj,ej⟩ := pc276 pi
  have pos : cond a 15 = true := by rw [fa,returned]; decide
  have ok : cond c 14 = true := by
    have got : gpr b 0 = 5 := by rw [eb,ea]; exact returned
    have want : gpr b 2 = 5 := by rw [eb,ea]; exact size
    rw [fc,got,want]; decide
  have left : octet d 1 = 1 := by rw [octet,ed,ec,eb,pos]; exact setWidth_mergeGPR8 _ _
  have right : octet d 2 = 1 := by rw [octet,ed,ok]; exact setWidth_mergeGPR8 _ _
  have valid : cond e 4 = false := by rw [fe,left,right]; decide
  have one : octet g 1 = 1 := by rw [octet,eg,ef,ee]; exact left
  have two : octet g 2 = 1 := by rw [octet,eg,ef,ee]; exact right
  rw [fi,one,two] at pj
  have old : dword e 0 = 5 := by rw [dword,ee,ed,ec,eb,ea]; exact congrArg (BitVec.setWidth 32) returned
  have wrote : dword f 0 = 5 := by
    rw [dword,ef,valid,old]; exact ToolsArgs.narrow32 _
  have off : dword f 8 = 0 := by rw [dword,ef,ee,ed,ec,eb,ea]; exact congrArg (BitVec.setWidth 32) offset
  have endAt : dword j 0 = 5 := by
    rw [dword,ej,ei,eg,wrote,off]
    exact (ToolsArgs.narrow32 _).trans (by decide)
  obtain ⟨t,pt,et⟩ := afterHeader pj.toSite endAt
  refine ⟨t,pj.route.join pt.route,pt.toSite,pt.mem.trans pj.mem,?_,?_,?_,?_⟩
  all_goals rw [et,ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl

private theorem pc287 (h : ToolsTrace.Cursor outputCode origin s 0x287) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x28a ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x28a
    (xor_r32_r32_rex_effect_step 0x100000287 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000287 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 14) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc28a (h : ToolsTrace.Cursor outputCode origin s 0x28a)
    (read : DataReadable s 0x10000c000 8) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x291 ∧
      gpr t = setReg (gpr s) 10 (memLoad s.external 0x10000c000 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x291
    (mov_r64_m64_effect_step_data 0x10000028a 0x4c (by decide) 2 (.rip 0xbd6f) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000028a 0x4c (by decide) 2 (.rip 0xbd6f) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

private theorem pc291 (h : ToolsTrace.Cursor outputCode origin s 0x291)
    (read : DataReadable s 0x10000c008 4) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x298 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external 0x10000c008 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x298
    (mov_r32_m32_effect_step_data 0x100000291 0x44 (by decide) 0 (.rip 0xbd70) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000291 0x44 (by decide) 0 (.rip 0xbd70) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc298 (h : ToolsTrace.Cursor outputCode origin s 0x298) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x29a ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x29a
    (xor_r32_r32_effect_step 0x100000298 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000298 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc29a (h : ToolsTrace.Cursor outputCode origin s 0x29a) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2a0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2a0
    (nop_m_effect_step 0x10000029a [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x10000029a [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc2a0 (h : ToolsTrace.Cursor outputCode origin s 0x2a0) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2a3 ∧
      gpr t = setReg (gpr s) 9 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2a3
    (mov_r32_r32_rex_effect_step 0x1000002a0 0x41 0xc1 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000002a0 0x41 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc2a3 (h : ToolsTrace.Cursor outputCode origin s 0x2a3) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2a6 ∧
      gpr t = setReg (gpr s) 2 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2a6
    (mov_r32_r32_rex_effect_step 0x1000002a3 0x44 0xc2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000002a3 0x44 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc2a6 (h : ToolsTrace.Cursor outputCode origin s 0x2a6) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x2a8 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - dword s 0).setWidth 64) ∧
      cond t 6 = decide ((dword s 2).toNat ≤ (dword s 0).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2a8
    (sub_r32_r32_effect_step 0x1000002a6 0xc2 (by decide))
    (sub_r32_r32_effect_exact 0x1000002a6 0xc2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl),?_⟩
  have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 0) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem pc2a8 (h : ToolsTrace.Cursor outputCode origin s 0x2a8) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 6 then 0x2e4 else 0x2aa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 6 then 0x2e4 else 0x2aa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002a8) (jcc_rel8_effect_step 0x1000002a8 6 0x3a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002a8) (jcc_rel8_effect_exact 0x1000002a8 6 0x3a) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x2e4 else pcAt 0x2aa) = _
                          cases cond s 6 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

structure ReplyBuffer (s : CPU) (xs : Bytes) : Prop where
  image : Loaded s.external
  pointer : memLoad s.external 0x10000c000 64 = replyBufferAddr
  size : Resident s.external 0x10000c008 (le32 xs.length)
  data : Resident s.external replyBufferAddr xs
  pos : 0 < xs.length
  bound : xs.length ≤ 16384

theorem ReplyBuffer.same (h : ReplyBuffer s xs) (mem : t.external = s.external) : ReplyBuffer t xs := by
  exact ⟨by rw [mem]; exact h.image,by rw [mem]; exact h.pointer,by rw [mem]; exact h.size,
    by rw [mem]; exact h.data,h.pos,h.bound⟩

theorem ReplyBuffer.move {P : Nat → Prop} (h : ReplyBuffer s xs) (change : Changed s.external t.external P)
    (low : ∀ i, P i → 0x103ef0000 ≤ i) : ReplyBuffer t xs := by
  have bound : xs.length ≤ 16384 := h.bound
  have p : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have size : (0x10000c008 : Word).toNat + (le32 xs.length).length = 0x10000c00c := rfl
  have d : replyBufferAddr.toNat = 0x10002c200 := rfl
  refine ⟨change.live h.image,?_,?_,?_,h.pos,h.bound⟩
  · rw [change.load _ _ (by decide) (by intro j _ _ bad; have := low j bad; omega),h.pointer]
  · exact change.bytes h.size (by omega) (by intro j _ _ bad; have := low j bad; omega)
  · exact change.bytes h.data (by omega) (by intro j _ _ bad; have := low j bad; omega)

theorem ReplyBuffer.length (h : ReplyBuffer s xs) :
    memLoad s.external 0x10000c008 32 = word32 xs.length := by
  have len := resident32 (x := xs.length.toUInt8) (y := (xs.length/256).toUInt8)
    (z := (xs.length/65536).toUInt8) (w := (xs.length/16777216).toUInt8) (xs := []) h.size
  have bound : xs.length < 2^32 := Nat.lt_of_le_of_lt h.bound (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [len,le32_exact bound,natWord32 bound]

theorem beginBody (h : Binary.Site outputCode s 0x287) (cap : gpr s 13 = 4096)
    (p : ReplyBuffer s xs) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ Issuing t 0x2c4 replyBufferAddr xs.length ∧ t.external = s.external ∧
      gpr t 9 = 0 ∧ gpr t 10 = replyBufferAddr ∧ dword t 8 = word32 xs.length ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,pa,ea⟩ := pc287 h.tracked
  have ma : Loaded a.external := by rw [pa.mem]; exact p.image
  obtain ⟨b,pb,eb⟩ := pc28a pa (ma.read (by unfold Area; decide))
  have mb : Loaded b.external := by rw [pb.mem]; exact p.image
  obtain ⟨c,pc,ec⟩ := pc291 pb (mb.read (by unfold Area; decide))
  obtain ⟨d,pd,ed⟩ := pc298 pc
  obtain ⟨e,pe,ee⟩ := pc29a pd
  obtain ⟨f,pf,ef⟩ := pc2a0 pe
  obtain ⟨g,pg,eg⟩ := pc2a3 pf
  obtain ⟨i,pi,ei,fi⟩ := pc2a6 pg
  obtain ⟨j,pj,ej⟩ := pc2a8 pi
  have total : dword f 8 = word32 xs.length := by
    rw [dword,ef,ee,ed,ec,pb.mem,p.length]; exact ToolsArgs.narrow32 _
  have size : dword g 2 = word32 xs.length := by rw [dword,eg,total]; exact ToolsArgs.narrow32 _
  have z : dword e 0 = 0#32 := by rw [dword,ee,ed,BitVec.xor_self]; rfl
  have zero : dword g 0 = 0#32 := by rw [dword,eg,ef]; exact z
  have limit : gpr j 13 = 4096 := by rw [ej,ei,eg,ef,ee,ed,ec,eb,ea]; exact cap
  have small := natWord32 (Nat.lt_of_le_of_lt p.bound (by decide))
  rw [fi,size,zero,small,show (0#32).toNat = 0 by rfl,decide_eq_false (Nat.not_le.mpr p.pos)] at pj
  have ptr : gpr j 10 = replyBufferAddr := by rw [ej,ei,eg,ef,ee,ed,ec,eb,pa.mem,p.pointer]; rfl
  have len : dword j 2 = word32 xs.length := by
    rw [dword,ej,ei,zero,size,BitVec.sub_zero]; exact ToolsArgs.narrow32 _
  have off : gpr j 9 = 0 := by rw [ej,ei,eg,ef,z]; rfl
  obtain ⟨t,pt,call,count,idx,buf,keep,_,sp,bp,args⟩ := writeBodyFrame pj.toSite limit
  rw [len,small,dword,off,ptr,show ((0 : Word).setWidth 32).setWidth 64 = 0#64 by rfl,
    BitVec.zero_add] at call
  refine ⟨t,pj.route.join pt.route,⟨pt.toSite,call,keep.trans limit⟩,
    pt.mem.trans pj.mem,idx.trans off,buf.trans ptr,?_,?_,?_,?_⟩
  · rw [dword,count,ej,ei,eg]; exact total
  · rw [sp,ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  · rw [bp,ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl
  · rw [args,ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl

theorem remaining {off size : Nat} (h : Binary.Site outputCode s 0x2a0)
    (offset : dword s 0 = word32 off) (total : dword s 8 = word32 size)
    (le : off ≤ size) (small : size ≤ 16384) :
    ∃ t, ToolsTrace.Cursor outputCode s t (if size ≤ off then 0x2e4 else 0x2aa) ∧
      dword t 2 = word32 (size - off) ∧ dword t 8 = word32 size ∧
      dword t 9 = word32 off ∧ gpr t 10 = gpr s 10 ∧ gpr t 13 = gpr s 13 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨f,pf,ef⟩ := pc2a0 h.tracked
  obtain ⟨g,pg,eg⟩ := pc2a3 pf
  obtain ⟨i,pi,ei,fi⟩ := pc2a6 pg
  obtain ⟨j,pj,ej⟩ := pc2a8 pi
  have a : dword f 8 = word32 size := by rw [dword,ef]; exact total
  have b : dword g 2 = word32 size := by rw [dword,eg,a]; exact ToolsArgs.narrow32 _
  have c : dword g 0 = word32 off := by rw [dword,eg,ef]; exact offset
  simp only [fi,b,c,natWord32 (i := size) (by omega),natWord32 (i := off) (by omega),decide_eq_true_eq] at pj
  refine ⟨j,pj,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [dword,ej,ei,b,c]
    refine (ToolsArgs.narrow32 _).trans ?_
    unfold Controller.word32
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  · rw [dword,ej,ei,eg]; exact a
  · rw [dword,ej,ei,eg,ef,offset]; exact ToolsArgs.narrow32 _
  all_goals rw [ej,ei,eg,ef]; rfl

theorem nextBody {off size : Nat} (h : Binary.Site outputCode s 0x2a0)
    (offset : dword s 0 = word32 off) (total : dword s 8 = word32 size)
    (more : off < size) (small : size ≤ 16384)
    (base : gpr s 10 = replyBufferAddr) (cap : gpr s 13 = 4096) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧
      Issuing t 0x2c4 (bump replyBufferAddr off) (size - off) ∧
      t.external = s.external ∧ dword t 9 = word32 off ∧
      gpr t 10 = replyBufferAddr ∧ dword t 8 = word32 size ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨j,pj,len,all,idx,ptr,keep,sp,bp,args⟩ := remaining h offset total (Nat.le_of_lt more) small
  rw [ite_eq_right (Nat.not_le.mpr more)] at pj
  obtain ⟨t,pt,call,n,o,b,c,_,sp2,bp2,args2⟩ := writeBodyFrame pj.toSite (keep.trans cap)
  rw [len,natWord32 (by omega),idx,Controller.widen32 (by omega),ptr,base,BitVec.add_comm] at call
  refine ⟨t,pj.route.join pt.route,⟨pt.toSite,call,c.trans (keep.trans cap)⟩,
    pt.mem.trans pj.mem,?_,b.trans (ptr.trans base),?_,sp2.trans sp,bp2.trans bp,args2.trans args⟩
  · rw [dword,o]; exact idx
  · rw [dword,n]; exact all

theorem nonpositive (x : Word) (h : x.toInt ≤ 0) :
    (!((x == 0) || x.msb)) = false := by
  cases sign : x.msb with
  | true => simp
  | false =>
    rw [BitVec.toInt_eq_toNat_of_msb sign] at h
    have zero : x = 0 := BitVec.eq_of_toNat_eq (show x.toNat = 0 by omega)
    simp [zero]

theorem headerStopped (h : Binary.Site outputCode s 0x25f) (err : (gpr s 0).toInt ≤ 0) :
    ∃ t, ToolsTrace.Cursor outputCode s t 0x278 ∧
      gpr t 8 = gpr s 8 ∧ gpr t 14 = gpr s 14 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea,fa⟩ := pc25f h.tracked
  obtain ⟨b,pb,eb⟩ := pc262 pa
  obtain ⟨c,pc,ec,fc⟩ := pc265 pb
  obtain ⟨d,pd,ed⟩ := pc268 pc
  obtain ⟨e,pe,ee,fe⟩ := pc26b pd
  obtain ⟨f,pf,ef⟩ := pc26d pe
  obtain ⟨g,pg,eg⟩ := pc271 pf
  obtain ⟨i,pi,ei,fi⟩ := pc274 pg
  obtain ⟨j,pj,ej⟩ := pc276 pi
  have pos : cond a 15 = false := fa.trans (nonpositive _ err)
  have left : octet d 1 = 0 := by rw [octet,ed,ec,eb,pos]; exact setWidth_mergeGPR8 _ _
  have one : octet g 1 = 0 := by rw [octet,eg,ef,ee]; exact left
  have z : (0 : BitVec 8) &&& octet g 2 = 0 := BitVec.zero_and
  rw [fi,one,z] at pj
  refine ⟨j,pj,?_,?_,?_,?_⟩
  all_goals rw [ej,ei,eg,ef,ee,ed,ec,eb,ea]; rfl

end JobChannel.HTTPS.Agent.ProcessResults
