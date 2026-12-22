import Harness.Proofs.ProcessResultsTextAscii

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
variable {s t u origin : CPU}
open _root_.JobChannel.Harness (text)
open ToolsElf (utfCode utfFound)
open Controller (word32 natWord32 octet_wide)
open Controller.UTF8 (widthAfter Scalar Units)
variable {x y : UInt8} {xs ys rest : Bytes} {pc : Nat}

private theorem pc340 (h : ToolsTrace.Cursor utfCode origin s 0x340) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x344 ∧
      gpr t = setReg (gpr s) 7 (((gpr s 10 + 11).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x344
    (lea_r32_rex_effect_step 0x100000340 0x41 (by decide) 7 (.base 10 (.d8 0xb)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000340 0x41 (by decide) 7 (.base 10 (.d8 0xb)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc344 (h : ToolsTrace.Cursor utfCode origin s 0x344) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x348 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 7).toNat < 205) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x348
    (cmp_r8_imm8_rex_effect_step 0x100000344 0x40 0xff 0xcd (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000344 0x40 0xff 0xcd (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (octet s 7) 205 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
  rfl

private theorem pc348 (h : ToolsTrace.Cursor utfCode origin s 0x348) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 2 then 0x370 else 0x34a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x370 else 0x34a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000348) (jcc_rel8_effect_step 0x100000348 2 0x26) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000348) (jcc_rel8_effect_exact 0x100000348 2 0x26) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x370 else pcAt 0x34a) = _
                          cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc34a (h : ToolsTrace.Cursor utfCode origin s 0x34a) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x34e ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 10).toNat < 240) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x34e
    (cmp_r8_imm8_rex_effect_step 0x10000034a 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x10000034a 0x41 0xfa 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (octet s 10) 240 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
  rfl

private theorem pc34e (h : ToolsTrace.Cursor utfCode origin s 0x34e) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x354 ∧
      gpr t = setReg (gpr s) 9 (3) ∧ cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x354
    (mov_r32_imm32_rex_effect_step 0x10000034e 0x41 0xb9 (by decide) (by decide) 0x3)
    (mov_r32_imm32_rex_effect_exact 0x10000034e 0x41 0xb9 (by decide) (by decide) 0x3)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl),?_⟩
  have f : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl
  rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem pc354 (h : ToolsTrace.Cursor utfCode origin s 0x354) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x358 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 - (0 + BitVec.ofNat 32 (CoreTransfer.status s).CF.toNat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x358
    (X86Proofs.Lift.StepEffect.atFlags fun c => (sbb_r32_imm8_rex_effect_step 0x100000354 0x41 0xd9 0x0 c (by decide) (by decide) (by decide)))
    (X86Proofs.Lift.StepExact.atFlags fun c => (sbb_r32_imm8_rex_effect_exact 0x100000354 0x41 0xd9 0x0 c (by decide) (by decide) (by decide)))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc358 (h : ToolsTrace.Cursor utfCode origin s 0x358) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x35c ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 10).toNat < 224) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x35c
    (cmp_r8_imm8_rex_effect_step 0x100000358 0x41 0xfa 0xe0 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000358 0x41 0xfa 0xe0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (octet s 10) 224 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
  rfl

private theorem pc35c (h : ToolsTrace.Cursor utfCode origin s 0x35c) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x361 ∧
      gpr t = setReg (gpr s) 7 (1) ∧ cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x361
    (mov_r32_imm32_effect_step 0x10000035c 0xbf (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000035c 0xbf (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl),?_⟩
  have f : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
  rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem pc361 (h : ToolsTrace.Cursor utfCode origin s 0x361) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x365 ∧
      gpr t = setReg (gpr s) 9 ((if cond s 2 then dword s 7 else dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x365
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000361 2 0x44 (by decide) 0xcf (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000361 2 0x44 (by decide) 0xcf (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc365 (h : ToolsTrace.Cursor utfCode origin s 0x365) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x368 ∧
      gpr t = setReg (gpr s) 7 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x368
    (mov_r32_r32_rex_effect_step 0x100000365 0x44 0xc7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000365 0x44 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc368 (h : ToolsTrace.Cursor utfCode origin s 0x368) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x36b ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 - dword s 9).setWidth 64) ∧
      cond t 3 = !decide ((dword s 7).toNat < (dword s 9).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x36b
    (sub_r32_r32_rex_effect_step 0x100000368 0x44 0xcf (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000368 0x44 0xcf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl),?_⟩
  have f : (CoreTransfer.status t).CF = decide ((dword s 7).toNat < (dword s 9).toNat) := e.flags.1
  rw [CoreTransfer.cond,condHolds_3,f]

private theorem pc36b (h : ToolsTrace.Cursor utfCode origin s 0x36b) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 3 then 0x37d else 0x36d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x37d else 0x36d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000036b) (jcc_rel8_effect_step 0x10000036b 3 0x10) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000036b) (jcc_rel8_effect_exact 0x10000036b 3 0x10) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x37d else pcAt 0x36d) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem subtractWidth {a b : Nat} (small : a+b < 2^32) :
    word32 (a+b) - word32 a = word32 b := by
  apply BitVec.eq_of_toNat_eq
  have lo := natWord32 (i := a) (by omega)
  have top := natWord32 small
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),top,lo,natWord32 (by omega)]
  omega

private theorem classified : ∀ b : UInt8, 194 ≤ b.toNat → b.toNat ≤ 244 →
    decide (((((b.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 205)
      = false := by decide +kernel

private theorem width (b : UInt8) :
    (if decide (b.toNat < 224) then (1 : BitVec 32) else
      (((3 : BitVec 32) - (0 + BitVec.ofNat 32 (decide (b.toNat < 240)).toNat)).setWidth 64).setWidth 32)
      = word32 (widthAfter b) := by
  unfold widthAfter
  by_cases lo : b.toNat < 224
  · rw [decide_eq_true lo,ite_eq_left lo]; rfl
  by_cases mid : b.toNat < 240
  · rw [decide_eq_false lo,decide_eq_true mid,ite_eq_right lo,ite_eq_left mid]; rfl
  · rw [decide_eq_false lo,decide_eq_false mid,ite_eq_right lo,ite_eq_right mid]; rfl

theorem readWidth (h : Lead origin s 0x340 x xs) (lo : 194 ≤ x.toNat) (hi : x.toNat ≤ 244) :
    ∃ t, Lead origin t 0x365 x xs ∧ dword t 9 = word32 (widthAfter x) := by
  obtain ⟨a,pa,ea⟩ := pc340 h.cursor
  obtain ⟨b,pb,eb,tr⟩ := pc344 pa
  obtain ⟨c,pc,ec⟩ := pc348 pb
  rw [tr,octet,ea,h.byte] at pc
  change ToolsTrace.Cursor utfCode origin c (if decide
    (((((x.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 205)
    then 0x370 else 0x34a) at pc
  rw [classified x lo hi,ite_eq_right (by decide : false ≠ true)] at pc
  obtain ⟨d,pd,ed,cf⟩ := pc34a pc
  obtain ⟨e,pe,ee,ecf⟩ := pc34e pd
  obtain ⟨f,pf,ef⟩ := pc354 pe
  obtain ⟨g,pg,eg,bound⟩ := pc358 pf
  obtain ⟨i,pi,ei,ib⟩ := pc35c pg
  obtain ⟨t,pt,et⟩ := pc361 pi
  have byte : octet c 10 = x.toBitVec := by
    rw [octet,ec,eb,ea]
    change (gpr s 10).setWidth 8 = _
    rw [h.byte,octet_wide]
  have byte' : octet f 10 = x.toBitVec := by rw [octet,ef,ee,ed]; exact byte
  have carry : (CoreTransfer.status e).CF = decide (x.toNat < 240) := by
    change cond e 2 = _
    rw [ecf,cf,byte]; rfl
  have one : dword i 7 = 1 := by rw [dword,ei]; rfl
  have large : dword i 9 = (((3 : BitVec 32) -
      (0 + BitVec.ofNat 32 (decide (x.toNat < 240)).toNat)).setWidth 64).setWidth 32 := by
    rw [dword,ei,eg,ef,carry,dword,ee]; rfl
  have keep : Keep s t [7,9] := by
    intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2]
  refine ⟨t,⟨pt,?_,?_,?_,h.small,?_,?_,?_,?_⟩,?_⟩
  · rw [keep 1 (by decide)]; exact h.pointer
  · rw [pt.mem,← h.cursor.mem,keep 1 (by decide)]; exact h.data
  · rw [dword,keep 8 (by decide)]; exact h.left
  · rw [keep 0 (by decide),h.value]
  · rw [keep 5 (by decide),h.saved]
  · rw [keep 13 (by decide),keep 4 (by decide),keep 14 (by decide),keep 12 (by decide)]; exact h.cap
  · rw [keep 10 (by decide),h.byte]
  · rw [dword,et,ib,bound,byte',one,large]
    exact (ToolsArgs.narrow32 _).trans (width x)

structure Continuations (origin s : CPU) (pc : Nat) (xs rest : Bytes) : Prop where
  cursor : ToolsTrace.Cursor utfCode origin s pc
  pointer : Area (gpr s 1) (xs ++ rest).length
  data : Resident s.external (gpr s 1) (xs ++ rest)
  left : dword s 7 = word32 rest.length
  small : (xs ++ rest).length < 2^32
  value : gpr s 0 = gpr origin 0
  saved : gpr s 5 = gpr origin 5
  cap : gpr s 13 = gpr origin 13 ∧ gpr s 4 = gpr origin 4 ∧ gpr s 14 = gpr origin 14 ∧ gpr s 12 = gpr origin 12

theorem Continuations.move {i : Nat} (h : Continuations origin s i xs rest)
    (next : ToolsTrace.Cursor utfCode origin t pc) (same : gpr t = gpr s) :
    Continuations origin t pc xs rest :=
  ⟨next,by rw [same]; exact h.pointer,by rw [next.mem,← h.cursor.mem,same]; exact h.data,
   by rw [dword,same]; exact h.left,h.small,by rw [same,h.value],
   by rw [same,h.saved],by rw [same]; exact h.cap⟩

theorem Continuations.byte (h : Continuations origin s pc (y::ys) rest)
    (image : Loaded origin.external) :
    DataReadable s (gpr s 1 + 0) 1 ∧ memLoad s.external (gpr s 1 + 0) 8 = y.toBitVec := by
  have live : Loaded s.external := h.cursor.mem.symm ▸ image
  have ok := h.pointer
  rw [List.length_append,List.length_cons] at ok
  unfold Area at ok
  have zero : gpr s 1 + 0 = gpr s 1 := by simp
  rw [zero]
  refine ⟨live.read (by unfold Area; omega),byte_load ?_⟩
  have data := h.data 0 (by simp)
  rw [bump_zero] at data
  exact data

theorem reserve (h : Lead origin s 0x340 x ((y :: ys) ++ rest)) (ok : Scalar x y ys) :
    ∃ t, Continuations origin t 0x37d (y::ys) rest ∧
      dword t 9 = word32 (y::ys).length ∧ gpr t 10 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,ha,width⟩ := readWidth h ok.low ok.high
  rw [← ok.count] at width
  obtain ⟨b,pb,eb⟩ := pc365 ha.cursor
  obtain ⟨c,pc,ec,cf⟩ := pc368 pb
  obtain ⟨t,pt,et⟩ := pc36b pc
  have count : dword b 7 = word32 ((y :: ys).length + rest.length) := by
    rw [dword,eb,ha.left,List.length_append]; exact ToolsArgs.narrow32 _
  have len : dword b 9 = word32 (y :: ys).length := by rw [dword,eb]; exact width
  have bound := h.small
  rw [List.length_append] at bound
  have le := Nat.le_add_right (y :: ys).length rest.length
  rw [cf,count,len,natWord32 bound,natWord32 (by omega),decide_eq_false (Nat.not_lt.mpr le),
    ite_eq_left (by rfl)] at pt
  have ptr : gpr t 1 = gpr a 1 := by rw [et,ec,eb]; rfl
  refine ⟨t,⟨pt,by rw [ptr]; exact ha.pointer,?_,?_,h.small,?_,?_,?_⟩,?_,?_⟩
  · rw [pt.mem,← ha.cursor.mem,ptr]; exact ha.data
  · rw [dword,et,ec,count,len,subtractWidth bound]
    exact ToolsArgs.narrow32 _
  · rw [et,ec,eb]; exact ha.value
  · rw [et,ec,eb]; exact ha.saved
  · rw [et,ec,eb]; exact ha.cap
  · rw [dword,et,ec]; exact len
  · rw [et,ec,eb]; exact ha.byte

end JobChannel.HTTPS.Agent.ProcessResults
