import Harness.Proofs.ProcessResultsTextSpecial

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

private theorem pc3cd (h : ToolsTrace.Cursor utfCode origin s 0x3cd) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3d0 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3d0
    (dec_r32_rex_effect_step 0x1000003cd 0x41 0xc9 (by decide) (by decide) (by decide))
    (dec_r32_rex_effect_exact 0x1000003cd 0x41 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc3d0 (h : ToolsTrace.Cursor utfCode origin s 0x3d0)
    (read : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3d3 ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 1 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3d3
    (movzx_r32_m8_effect_step_data 0x1000003d0 6 (.base 1 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000003d0 6 (.base 1 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc3d3 (h : ToolsTrace.Cursor utfCode origin s 0x3d3) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3d6 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3d6
    (inc_r64_effect_step 0x1000003d3 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000003d3 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc3d6 (h : ToolsTrace.Cursor utfCode origin s 0x3d6) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3da ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (octet s 6 &&& 192) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3da
    (and_r8_imm8_rex_effect_step 0x1000003d6 0x40 0xe6 0xc0 (by decide) (by decide) (by decide))
    (and_r8_imm8_rex_effect_exact 0x1000003d6 0x40 0xe6 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc3da (h : ToolsTrace.Cursor utfCode origin s 0x3da) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3de ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 - 1).setWidth 64) ∧ cond t 2 = decide ((dword s 9).toNat < 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3de
    (sub_r32_imm8_rex_effect_step 0x1000003da 0x41 0xe9 0x1 (by decide) (by decide) (by decide))
    (sub_r32_imm8_rex_effect_exact 0x1000003da 0x41 0xe9 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl),?_⟩
  have f : (CoreTransfer.status t).CF = decide ((dword s 9).toNat < 1) := e.flags.1
  rw [CoreTransfer.cond,condHolds_2,f]

private theorem pc3de (h : ToolsTrace.Cursor utfCode origin s 0x3de) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3e2 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3e2
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000003de 2 0x41 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000003de 2 0x41 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc3e2 (h : ToolsTrace.Cursor utfCode origin s 0x3e2) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3e6 ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 6 == 128) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3e6
    (cmp_r8_imm8_rex_effect_step 0x1000003e2 0x40 0xfe 0x80 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000003e2 0x40 0xfe 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (octet s 6) 128 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc3e6 (h : ToolsTrace.Cursor utfCode origin s 0x3e6) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3ea ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 6)) ∧ cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3ea
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x1000003e6 5 0x40 (by decide) 0xc6 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x1000003e6 5 0x40 (by decide) 0xc6 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl),?_⟩
  have f : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
  rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem pc3ea (h : ToolsTrace.Cursor utfCode origin s 0x3ea) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 5 then 0x373 else 0x3ec) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x373 else 0x3ec)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003ea) (jcc_rel8_effect_step 0x1000003ea 5 0x87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003ea) (jcc_rel8_effect_exact 0x1000003ea 5 0x87) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x373 else pcAt 0x3ec) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3ec (h : ToolsTrace.Cursor utfCode origin s 0x3ec) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x3ef ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x3ef
    (test_r8_r8_rex_effect_step 0x1000003ec 0x45 0xc0 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000003ec 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((octet s 8 &&& octet s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc3ef (h : ToolsTrace.Cursor utfCode origin s 0x3ef) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x3d0 else 0x3f1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x3d0 else 0x3f1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000003ef) (jcc_rel8_effect_step 0x1000003ef 4 0xdf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000003ef) (jcc_rel8_effect_exact 0x1000003ef 4 0xdf) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3d0 else pcAt 0x3f1) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc3f1 (h : ToolsTrace.Cursor utfCode origin s 0x3f1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x373 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x373
    (jmp_rel8_effect_step_data 0x1000003f1 0x80 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000003f1 0x80 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem highBits : ∀ x : UInt8, (x.toBitVec &&& 192 == 128) =
    decide (128 ≤ x.toNat ∧ x.toNat < 192) := by decide +kernel

private theorem oneLess (k : Nat) : word32 (k + 1) - 1 = word32 k := by
  unfold Controller.word32
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem enter (h : Continuations origin s 0x3cd (x::xs) rest)
    (count : dword s 9 = word32 (x::xs).length) :
    ∃ t, Continuations origin t 0x3d0 (x::xs) rest ∧ dword t 9 = word32 xs.length := by
  obtain ⟨t,pt,et⟩ := pc3cd h.cursor
  refine ⟨t,⟨pt,by rw [et]; exact h.pointer,?_,by rw [dword,et]; exact h.left,h.small,
    by rw [et]; exact h.value,by rw [et]; exact h.saved,by rw [et]; exact h.cap⟩,?_⟩
  · rw [pt.mem,← h.cursor.mem,et]; exact h.data
  · rw [dword,et,count,List.length_cons,oneLess]; exact ToolsArgs.narrow32 _

private theorem consume (h : Continuations origin s 0x3d0 (x::xs) rest)
    (count : dword s 9 = word32 xs.length) (image : Loaded origin.external)
    (ok : Controller.UTF8.Continuation x) :
    ∃ t, Continuations origin t 0x3ec xs rest ∧ dword t 9 = word32 xs.length - 1 ∧
      (octet t 8 = if xs.length = 0 then 1 else 0) ∧ octet t 6 = 0 := by
  obtain ⟨read,data⟩ := h.byte image
  obtain ⟨a,pa,ea⟩ := pc3d0 h.cursor read
  obtain ⟨b,pb,eb⟩ := pc3d3 pa
  obtain ⟨c,pc,ec⟩ := pc3d6 pb
  obtain ⟨d,pd,ed,fd⟩ := pc3da pc
  obtain ⟨e,pe,ee⟩ := pc3de pd
  obtain ⟨f,pf,ef,ff⟩ := pc3e2 pe
  obtain ⟨g,pg,eg,fg⟩ := pc3e6 pf
  obtain ⟨t,pt,et⟩ := pc3ea pg
  have n := h.small
  rw [List.length_append,List.length_cons] at n
  have len : dword c 9 = word32 xs.length := by rw [dword,ec,eb,ea]; exact count
  have carry : cond d 2 = decide (xs.length < 1) := by rw [fd,len,natWord32 (by omega)]
  have byte : octet b 6 = x.toBitVec := by rw [octet,eb,ea,data]; exact octet_wide _
  have leadingBits : octet e 6 = x.toBitVec &&& 192 := by
    rw [octet,ee,ed,ec,byte]; exact setWidth_mergeGPR8 _ _
  have flag : cond f 5 = false := by
    unfold Controller.UTF8.Continuation at ok
    rw [ff,leadingBits,highBits,decide_eq_true ok]; rfl
  rw [fg,flag,ite_eq_right (by decide : false ≠ true)] at pt
  have ptr : gpr t 1 = gpr s 1 + 1 := by rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
  have area := h.pointer
  rw [List.cons_append,List.length_cons] at area
  unfold Area at area
  refine ⟨t,⟨pt,?_,?_,?_,Nat.lt_of_succ_lt h.small,?_,?_,?_⟩,?_,?_,?_⟩
  · have plus : (gpr s 1 + 1).toNat = (gpr s 1).toNat + 1 := bump_nat _ 1 (by omega)
    rw [Area,ptr,plus]
    omega
  · rw [pt.mem,← h.cursor.mem,ptr]
    exact Resident.tail (d := [x]) h.data
  · rw [dword,et,eg,ef,ee,ed,ec,eb,ea]; exact h.left
  · rw [et,eg,ef,ee,ed,ec,eb,ea]; exact h.value
  · rw [et,eg,ef,ee,ed,ec,eb,ea]; exact h.saved
  · rw [et,eg,ef,ee,ed,ec,eb,ea]; exact h.cap
  · rw [dword,et,eg,ef,ee,ed,len]; exact ToolsArgs.narrow32 _
  · rw [octet,et,eg,ef,ee,carry]
    change (mergeGPR 8 (if decide (xs.length < 1) then 1 else 0) (gpr d 8)).setWidth 8 = _
    rw [setWidth_mergeGPR8]
    simp only [decide_eq_true_eq,Nat.lt_one_iff]
  · rw [octet,et,eg,flag]
    exact setWidth_mergeGPR8 _ _

private theorem consumeAll (h : Continuations origin s 0x3d0 (x::xs) rest)
    (count : dword s 9 = word32 xs.length) (image : Loaded origin.external)
    (ok : ∀ z ∈ x::xs, Controller.UTF8.Continuation z) :
    ∃ t, Scan origin t 0x310 rest := by
  induction xs generalizing s x with
  | nil =>
    obtain ⟨a,ha,_,last,flag⟩ := consume h count image (ok _ List.mem_cons_self)
    obtain ⟨b,pb,eb,z⟩ := pc3ec ha.cursor
    obtain ⟨c,pc,ec⟩ := pc3ef pb
    rw [z,last] at pc
    obtain ⟨d,pd,ed⟩ := pc3f1 pc
    have same := ed.trans (ec.trans eb)
    have next := ha.move pd same
    have scan : Scan origin d 0x373 rest :=
      ⟨pd,next.pointer,next.data,next.left,next.small,next.value,next.saved,next.cap⟩
    exact scan.resume (by rw [octet,same]; exact flag)
  | cons y ys ih =>
    obtain ⟨a,ha,len,last,_⟩ := consume h count image (ok _ List.mem_cons_self)
    obtain ⟨b,pb,eb,z⟩ := pc3ec ha.cursor
    obtain ⟨c,pc,ec⟩ := pc3ef pb
    rw [z,last,ite_eq_right (by simp : ¬ (y::ys).length = 0),ite_eq_left (by rfl)] at pc
    have same := ec.trans eb
    rw [List.length_cons,oneLess] at len
    exact ih (ha.move pc same) (by rw [dword,same]; exact len)
      (fun z hz => ok _ (List.mem_cons_of_mem _ hz))

private theorem leadBit : ∀ x : UInt8, 194 ≤ x.toNat →
    ((x.toBitVec.setWidth 64).setWidth 8).msb = true := by decide +kernel

theorem Scan.units (h : Scan origin s 0x310 xs) (mem : Loaded origin.external)
    (ok : Units xs) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x1eb ∧ gpr t 0 = gpr origin 0 ∧
      gpr t 5 = gpr origin 5 ∧ gpr t 13 = gpr origin 13 ∧ gpr t 4 = gpr origin 4 ∧ gpr t 14 = gpr origin 14 ∧ gpr t 12 = gpr origin 12 := by
  induction ok generalizing s with
  | nil => exact h.endOfData
  | @ascii x rest nz hi _ ih =>
    obtain ⟨t,head⟩ := lead h mem nz
    rw [asciiCheck x hi,ite_eq_right (by decide : false ≠ true)] at head
    obtain ⟨u,tail⟩ := asciiByte head
    exact ih tail
  | @more x y ys rest first _ ih =>
    have nz : x ≠ 0 := by
      intro eq
      have bound := first.low
      rw [eq] at bound
      exact (by decide : ¬ 194 ≤ (0 : UInt8).toNat) bound
    obtain ⟨t,head⟩ := lead h mem nz
    rw [leadBit x first.low,ite_eq_left rfl] at head
    obtain ⟨a,ha,len,hi⟩ := reserve head first
    obtain ⟨b,hb,same⟩ := special ha mem hi first
    obtain ⟨c,hc,count⟩ := enter hb (by rw [dword,same]; exact len)
    obtain ⟨u,tail⟩ := consumeAll hc count mem first.checked
    exact ih tail

theorem validateText (h : Binary.Site utfCode s 0x2f5) (live : Loaded s.external)
    (ptr : memLoad s.external 0x10000c000 64 = replyBufferAddr)
    (len : memLoad s.external 0x10000c008 32 = word32 xs.length)
    (space : Area replyBufferAddr xs.length) (bytes : Resident s.external replyBufferAddr xs)
    (small : xs.length < 2^32) (ok : text xs = true) :
    ∃ t, ToolsTrace.Cursor utfCode s t 0x1eb ∧ gpr t 0 = gpr s 0 ∧ gpr t 5 = gpr s 5 ∧
      gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨_,scan⟩ := Scan.start h live ptr len space bytes small
  exact scan.units live (Controller.UTF8.text_iff.mp ok)

end JobChannel.HTTPS.Agent.ProcessResults
