import Harness.Proofs.ProcessResultsInvalidExit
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

namespace Invalid

private theorem pc310 (h : ToolsTrace.Cursor utfCode origin s 0x310) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x312 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 7 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x312
    (test_r32_r32_effect_step 0x100000310 0xff (by decide))
    (test_r32_r32_effect_exact 0x100000310 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((dword s 7 &&& dword s 7) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc312 (h : ToolsTrace.Cursor utfCode origin s 0x312) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x1eb else 0x318) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1eb else 0x318)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000312) (jcc_rel32_effect_step 0x100000312 4 0xfffffed3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000312) (jcc_rel32_effect_exact 0x100000312 4 0xfffffed3) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1eb else pcAt 0x318) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc318 (h : ToolsTrace.Cursor utfCode origin s 0x318) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x31a ∧
      gpr t = setReg (gpr s) 2 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x31a
    (mov_r32_r32_effect_step 0x100000318 0xfa (by decide))
    (mov_r32_r32_effect_exact 0x100000318 0xfa (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc31a (h : ToolsTrace.Cursor utfCode origin s 0x31a)
    (read : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x31e ∧
      gpr t = setReg (gpr s) 10 ((memLoad s.external (gpr s 1 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x31e
    (movzx_r32_m8_rex_effect_step_data 0x10000031a 0x44 (by decide) 2 (.base 1 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x10000031a 0x44 (by decide) 2 (.base 1 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)⟩

private theorem pc31e (h : ToolsTrace.Cursor utfCode origin s 0x31e) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x321 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x321
    (inc_r64_effect_step 0x10000031e 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000031e 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc321 (h : ToolsTrace.Cursor utfCode origin s 0x321) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x325 ∧
      gpr t = setReg (gpr s) 8 (((gpr s 2 + (-1#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x325
    (lea_r32_rex_effect_step 0x100000321 0x44 (by decide) 0 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000321 0x44 (by decide) 0 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc325 (h : ToolsTrace.Cursor utfCode origin s 0x325) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x328 ∧
      gpr t = setReg (gpr s) 6 (mergeGPR 8 1 (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x328
    (mov_r8_imm8_rex_effect_step 0x100000325 0x40 (by decide) 0xb6 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100000325 0x40 (by decide) 0xb6 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc328 (h : ToolsTrace.Cursor utfCode origin s 0x328) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x32b ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 10 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x32b
    (test_r32_r32_rex_effect_step 0x100000328 0x45 0xd2 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000328 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((dword s 10 &&& dword s 10) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc32b (h : ToolsTrace.Cursor utfCode origin s 0x32b) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 4 then 0x370 else 0x32d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x370 else 0x32d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000032b) (jcc_rel8_effect_step 0x10000032b 4 0x43) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000032b) (jcc_rel8_effect_exact 0x10000032b 4 0x43) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x370 else pcAt 0x32d) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc32d (h : ToolsTrace.Cursor utfCode origin s 0x32d) :
    ∃ t, ToolsTrace.Cursor utfCode origin t 0x330 ∧
      gpr t = gpr s ∧ cond t 8 = (octet s 10).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x330
    (test_r8_r8_rex_effect_step 0x10000032d 0x45 0xd2 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x10000032d 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).SF = (octet s 10 &&& octet s 10).msb := e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem pc330 (h : ToolsTrace.Cursor utfCode origin s 0x330) :
    ∃ t, ToolsTrace.Cursor utfCode origin t (if cond s 8 then 0x340 else 0x332) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x340 else 0x332)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000330) (jcc_rel8_effect_step 0x100000330 8 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000330) (jcc_rel8_effect_exact 0x100000330 8 0xe) (fun _ h => ⟨h, fun _ => (Nat.lt_of_lt_of_le (by decide) wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x340 else pcAt 0x332) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
variable {xs : Bytes} {b : UInt8}

private theorem decrement {n : Nat} (small : n+1 < 2^32) :
    (((((word32 (n+1)).setWidth 64) + (-1#64)).setWidth 32).setWidth 64).setWidth 32 =
      word32 n := by
  rw [ToolsArgs.narrow32,widen32 small,word,BitVec.ofNat_add,BitVec.add_assoc]
  change (BitVec.ofNat 64 n + 0#64).setWidth 32 = _
  rw [BitVec.add_zero]
  exact shrink32 (by omega)

private theorem more (h : Scan origin s 0x310 (b :: xs)) :
    ∃ t, Scan origin t 0x318 (b :: xs) := by
  obtain ⟨a,pa,ea,zero⟩ := pc310 h.cursor
  obtain ⟨t,pt,et⟩ := pc312 pa
  have ne : dword s 7 ≠ 0 := by
    rw [h.left]
    intro eq
    have size := natWord32 h.small
    rw [eq] at size
    cases size
  rw [zero,ite_eq_right (mt beq_iff_eq.mp ne)] at pt
  have same := et.trans ea
  exact ⟨t,pt,by rw [same]; exact h.pointer,by rw [pt.mem,same,← h.cursor.mem]; exact h.data,
    by rw [dword,same]; exact h.left,h.small,by rw [same,h.value],by rw [same,h.saved],by rw [same]; exact h.cap⟩

private theorem nonzero : ∀ b : UInt8, b ≠ 0 →
    ((b.toBitVec.setWidth 64).setWidth 32 == 0) = false := by decide +kernel

theorem readLead (h : Scan origin s 0x310 (b :: xs)) (mem : Loaded origin.external)
    : Rejected origin ∨ (b ≠ 0 ∧ ∃ t, Lead origin t
      (if ((b.toBitVec.setWidth 64).setWidth 8).msb then 0x340 else 0x332) b xs ∧
      Guard origin t ∧ octet t 6 = 1) := by
  obtain ⟨q,hq⟩ := more h
  obtain ⟨a,pa,ea⟩ := pc318 hq.cursor
  have valid : Loaded a.external := pa.mem.symm ▸ mem
  have area := hq.pointer
  rw [List.length_cons] at area
  unfold Area at area
  have address : gpr a 1 + 0 = gpr q 1 := by
    rw [ea]
    change gpr q 1 + 0#64 = _
    rw [BitVec.add_zero]
  obtain ⟨c,pc,ec⟩ := pc31a pa (valid.read (by rw [address]; unfold Area; omega))
  have data : memLoad a.external (gpr a 1 + 0) 8 = b.toBitVec := by
    rw [address,pa.mem,← hq.cursor.mem]
    have head := hq.data 0 (by simp)
    rw [bump_zero,List.getElem_cons_zero] at head
    exact byte_load head
  rw [data] at ec
  obtain ⟨d,pd,ed⟩ := pc31e pc
  obtain ⟨e,pe,ee⟩ := pc321 pd
  obtain ⟨g,pg,eg⟩ := pc325 pe
  obtain ⟨l,pl,el,z⟩ := pc328 pg
  obtain ⟨m,pm,em⟩ := pc32b pl
  have gb : gpr g 10 = b.toBitVec.setWidth 64 := by rw [eg,ee,ed,ec]; rfl
  have count : dword g 2 ≠ 0 := by
    rw [dword,eg,ee,ed,ec,ea]
    change ((dword q 7).setWidth 64).setWidth 32 ≠ 0
    rw [ToolsArgs.narrow32,hq.left]
    intro eq
    have size := natWord32 hq.small
    rw [eq] at size
    cases size
  have guard : Guard origin g := ⟨count,by rw [eg,ee,ed,ec,ea]; exact hq.saved,
    by rw [eg,ee,ed,ec,ea]; exact hq.cap⟩
  have flag : octet g 6 = 1 := by rw [octet,eg]; exact setWidth_mergeGPR8 _ _
  rw [z,dword,gb] at pm
  by_cases pos : b = 0
  · rw [pos] at pm
    exact .inl (rejectEarly pm (guard.move (em.trans el)) (by rw [octet,em,el]; exact flag))
  rw [nonzero b pos,ite_eq_right (by decide : false ≠ true)] at pm
  obtain ⟨o,po,eo,sgn⟩ := pc32d pm
  obtain ⟨t,pt,et⟩ := pc330 po
  rw [sgn,octet,em,el,gb] at pt
  have same : gpr t = gpr g := et.trans (eo.trans (em.trans el))
  have ptr : gpr t 1 = gpr q 1 + 1 := by rw [same,eg,ee,ed,ec,ea]; rfl
  refine .inr ⟨pos,t,⟨pt,?_,?_,?_,Nat.lt_of_succ_lt hq.small,?_,?_,?_,by rw [same,gb]⟩,
    guard.move same,by rw [octet,same]; exact flag⟩
  · rw [ptr]
    have plus : (gpr q 1 + 1).toNat = (gpr q 1).toNat + 1 := bump_nat _ 1 (by omega)
    rw [Area,plus]
    omega
  · rw [pt.mem,← hq.cursor.mem,ptr]
    exact Resident.tail (d := [b]) hq.data
  · rw [dword,same,eg,ee,ed,ec,ea,hq.left]
    exact decrement hq.small
  · rw [same,eg,ee,ed,ec,ea]; exact hq.value
  · rw [same,eg,ee,ed,ec,ea]; exact hq.saved
  · rw [same,eg,ee,ed,ec,ea]; exact hq.cap

end Invalid
end JobChannel.HTTPS.Agent.ProcessResults
