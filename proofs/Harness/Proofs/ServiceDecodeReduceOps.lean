import Harness.Proofs.Controller.ReplyStore
import Harness.Proofs.ServiceDecodeHistoryOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

def reduceCode : Region := ⟨0x3602, [
    0x43,0x89,0x3c,0xba,0x4c,0x39,0xc8,0x73,0x1f,0x0f,0xb6,0x10,0x48,0x8d,0x35,0xdb,
    0x5b,0x02,0x00,0x80,0x3c,0x32,0x00,0x74,0x0f,0x48,0xff,0xc0,0x48,0x89,0x45,0xa8,
    0x4c,0x39,0xc8,0x75,0xe4,0x4c,0x89,0xc8,0x83,0xff,0x02,0x4c,0x8b,0x45,0xb8,0x77,
    0x29,0x4c,0x39,0xc8,0x0f,0x84,0xd3,0x00,0x00,0x00,0x31,0xd2,0x83,0xff,0x01,0x0f,
    0x94,0xc2,0xc1,0xe2,0x05,0x83,0xca,0x5d,0x0f,0xb6,0x30,0x39,0xf2,0x0f,0x85,0xba,
    0x00,0x00,0x00,0x48,0xff,0xc0,0x48,0x89,0x45,0xa8,0x48,0x8b,0x55,0xc0,0x43,0x89,
    0x54,0xba,0x04,0x48,0x8b,0x55,0xa0,0x89,0xc6,0x29,0xd6,0x43,0x89,0x74,0xba,0x10,
    0x45,0x85,0xc0,0x0f,0x84,0xda,0x00,0x00,0x00,0x45,0x89,0xc0,0x4d,0x89,0xc7,0x4c,
    0x39,0xc8,0x73,0x21,0x0f,0xb6,0x30,0x48,0x8d,0x3d,0x60,0x5b,0x02,0x00,0x80,0x3c,
    0x3e,0x00,0x74,0x11,0x48,0xff,0xc0,0x48,0x89,0x45,0xa8,0x4c,0x39,0xc8,0x75,0xe4,
    0xe9,0xff,0x08,0x00,0x00,0x4c,0x39,0xc8,0x0f,0x84,0xf6,0x08,0x00,0x00,0x0f,0xb6,
    0x38,0x83,0xff,0x2c,0x0f,0x84,0x8d,0x00,0x00,0x00,0x42,0x8b,0xb4,0xbd,0x1c,0xfe,
    0xff,0xff,0x48,0x8d,0x34,0xb6,0x45,0x31,0xc0,0x41,0x83,0x3c,0xb2,0x01,0x41,0x0f,
    0x94,0xc0,0x41,0xc1,0xe0,0x05,0x41,0x83,0xc8,0x5d,0x41,0x39,0xf8,0x0f,0x85,0xc1,
    0x08,0x00,0x00,0x4d,0x89,0xf8,0x49,0xff,0xc8,0x48,0xff,0xc0,0x48,0x89,0x45,0xa8,
    0x48,0x8b,0x7d,0xc0,0x41,0x89,0x7c,0xb2,0x04,0x89,0xc7,0x29,0xd7,0x41,0x89,0x7c,
    0xb2,0x10,0x4d,0x85,0xc0,0x0f,0x85,0x71,0xff,0xff,0xff,0xeb,0x46,0x44,0x89,0xc2,
    0x41,0xff,0xc0,0x48,0x8b,0x75,0xd0,0x89,0xb4,0x95,0x20,0xfe,0xff,0xff,0x4c,0x89,
    0x45,0xb8,0x41,0x83,0xf8,0x40,0x0f,0x84,0x78,0x08,0x00,0x00,0x48,0x81,0x7d,0xd0,
    0x00,0x00,0x01,0x00,0x48,0x8b,0x55,0xc0,0x48,0x89,0x55,0xd0,0x0f,0x82,0x5b,0xfa,
    0xff,0xff,0xe9,0x5d,0x08,0x00,0x00,0x48,0xff,0xc0,0x48,0x89,0x45,0xa8,0x4d,0x89,
    0xf8,0xeb,0xcb,0x4c,0x39,0xc8,0x73,0x1e,0x48,0x8d,0x35,0x8f,0x5a,0x02,0x00,0x0f,
    0xb6,0x10,0x80,0x3c,0x32,0x00,0x74,0x0e,0x48,0xff,0xc0,0x48,0x89,0x45,0xa8,0x4c,
    0x39,0xc8,0x75,0xeb,0xeb,0x0c,0x45,0x31,0xff,0x4c,0x39,0xc8,0x0f,0x85,0x25,0x08,
    0x00,0x00]⟩

theorem reduceFound : reduceCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3720 [DataModel σ] (h : Binary.Site reduceCode s 0x3720)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, PutBlock s t 0x3724 (gpr s 5 + (-72#64)) (gpr s 8) := by
  refine putBlock (n := 64) h 0x3724 w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100003720 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100003720 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3724 (h : Cursor reduceCode origin s 0x3724) :
    ∃ t, Cursor reduceCode origin t 0x3728 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 8 == (0x40 : BitVec 32)) := by
  obtain ⟨t,go,e⟩ := exec h 0x3728
    (cmp_r32_imm8_rex_effect_step 0x100003724 0x41 0xf8 0x40 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100003724 0x41 0xf8 0x40 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) ((0x40 : BitVec 32)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem x3728 [DataModel σ] (h : Cursor reduceCode origin s 0x3728) :
    ∃ t, Cursor reduceCode origin t (if cond s 4 then 0x3fa6 else 0x372e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x3fa6 else 0x372e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100003728)
      (jcc_rel32_effect_step 0x100003728 4 0x878) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100003728)
      (jcc_rel32_effect_exact 0x100003728 4 0x878) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3fa6 else pcAt 0x372e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x372e [DataModel σ] (h : Cursor reduceCode origin s 0x372e) (rd : DataReadable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, Cursor reduceCode origin t 0x3736 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 5 + (-48#64)) 64).toNat < ((0x10000 : Word)).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x3736
    (cmp_m64_imm32_effect_step_data 0x10000372e 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x10000)
    (cmp_m64_imm32_effect_exact_data 0x10000372e 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x10000)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-48#64)) 64) ((0x10000 : Word)) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem x3736 [DataModel σ] (h : Cursor reduceCode origin s 0x3736) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Cursor reduceCode origin t 0x373a ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + (-64#64)) 64) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := exec h 0x373a
    (mov_r64_m64_effect_step_data 0x100003736 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100003736 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem x373a [DataModel σ] (h : Binary.Site reduceCode s 0x373a)
    (w : DataWritable s (gpr s 5 + (-48#64)) 8) :
    ∃ t, PutBlock s t 0x373e (gpr s 5 + (-48#64)) (gpr s 2) ∧ CoreTransfer.status t = CoreTransfer.status s := by
  refine JobChannel.Controller.putBlockWithFlags (n := 64) h 0x373e w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x10000373a 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000373a 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)
    (fun _ e => e.agrees.agree .flags (by simp [movM64R64Effect]) rfl)

theorem x373e [DataModel σ] (h : Cursor reduceCode origin s 0x373e) :
    ∃ t, Cursor reduceCode origin t (if cond s 2 then 0x319f else 0x3744) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x319f else 0x3744)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000373e)
      (jcc_rel32_effect_step 0x10000373e 2 0xfffffa5b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000373e)
      (jcc_rel32_effect_exact 0x10000373e 2 0xfffffa5b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x319f else pcAt 0x3744) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3744 [DataModel σ] [StackModel σ] (h : Cursor reduceCode origin s 0x3744) :
    ∃ t, Cursor reduceCode origin t 0x3fa6 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x3fa6
    (jmp_rel32_effect_step_data 0x100003744 0x85d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100003744 0x85d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem x3749 (h : Cursor reduceCode origin s 0x3749) :
    ∃ t, Cursor reduceCode origin t 0x374c ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x374c
    (inc_r64_effect_step 0x100003749 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100003749 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem x374c [DataModel σ] (h : Binary.Site reduceCode s 0x374c)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, PutBlock s t 0x3750 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine putBlock (n := 64) h 0x3750 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x10000374c 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000374c 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem x3750 (h : Cursor reduceCode origin s 0x3750) :
    ∃ t, Cursor reduceCode origin t 0x3753 ∧
      gpr t = setReg (gpr s) 8 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := exec h 0x3753
    (mov_r64_r64_effect_step 0x100003750 0x4d 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100003750 0x4d 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem x3753 [DataModel σ] [StackModel σ] (h : Cursor reduceCode origin s 0x3753) :
    ∃ t, Cursor reduceCode origin t 0x3720 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x3720
    (jmp_rel8_effect_step_data 0x100003753 0xcb (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100003753 0xcb (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
