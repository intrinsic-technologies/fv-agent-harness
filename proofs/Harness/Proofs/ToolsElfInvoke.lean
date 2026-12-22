import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ToolsElfMain
import Harness.Proofs.Broker.Push
import Harness.Proofs.Broker.Context
import Harness.Proofs.Broker.PutBlock
import Harness.Proofs.Broker.DigitPosition
import Harness.Spec.Controller.UtfDecode
import Harness.Proofs.Controller.ReplyFields

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer

open JobChannel.Controller (word natWord natWord32 widen32 shrink32 ReplyHead)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at18b4 (h : Cursor dispatchCode origin s 0x18b4) :
    ∃ t, Cursor dispatchCode origin t 0x18b6 ∧
      gpr t = setReg (gpr s) 2 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x18b6
    (mov_r32_r32_effect_step 0x1000018b4 0xf2 (by decide))
    (mov_r32_r32_effect_exact 0x1000018b4 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at18b6 (h : Cursor dispatchCode origin s 0x18b6) :
    ∃ t, Cursor dispatchCode origin t 0x18b8 ∧
      gpr t = setReg (gpr s) 3 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x18b8
    (mov_r32_r32_effect_step 0x1000018b6 0xfb (by decide))
    (mov_r32_r32_effect_exact 0x1000018b6 0xfb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at18b8 (h : Cursor dispatchCode origin s 0x18b8) :
    ∃ t, Cursor dispatchCode origin t 0x18bf ∧
      gpr t = setReg (gpr s) 6 (0x10001c0d0) := by
  obtain ⟨t,go,e⟩ := exec h 0x18bf
    (lea_r64_effect_step 0x1000018b8 0x48 (by decide) 6 (.rip 0x1a811) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018b8 0x48 (by decide) 6 (.rip 0x1a811) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at18bf (h : Cursor dispatchCode origin s 0x18bf) :
    ∃ t, Cursor dispatchCode origin t 0x18c6 ∧
      gpr t = setReg (gpr s) 1 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := exec h 0x18c6
    (lea_r64_effect_step 0x1000018bf 0x48 (by decide) 1 (.rip 0x2a80a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018bf 0x48 (by decide) 1 (.rip 0x2a80a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem at18c6 (h : Cursor dispatchCode origin s 0x18c6) :
    ∃ t, Cursor dispatchCode origin t 0x18cd ∧
      gpr t = setReg (gpr s) 8 (0x100040220) := by
  obtain ⟨t,go,e⟩ := exec h 0x18cd
    (lea_r64_effect_step 0x1000018c6 0x4c (by decide) 0 (.rip 0x3e953) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018c6 0x4c (by decide) 0 (.rip 0x3e953) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem at18cd (h : Cursor dispatchCode origin s 0x18cd) :
    ∃ t, Cursor dispatchCode origin t 0x18d4 ∧
      gpr t = setReg (gpr s) 9 (0x100030210) := by
  obtain ⟨t,go,e⟩ := exec h 0x18d4
    (lea_r64_effect_step 0x1000018cd 0x4c (by decide) 1 (.rip 0x2e93c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018cd 0x4c (by decide) 1 (.rip 0x2e93c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem call18d4 [DataModel σ] [StackModel σ] (h : Binary.Site dispatchCode s 0x18d4)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x440 (pcAt 0x18d9) :=
  h.direct room 0x440 0x18d9 0xffffeb67 rfl rfl rfl rfl (by decide)

private theorem at18d9 (h : Cursor dispatchCode origin s 0x18d9) :
    ∃ t, Cursor dispatchCode origin t 0x18db ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x18db
    (test_r32_r32_effect_step 0x1000018d9 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000018d9 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at18db [DataModel σ] (h : Cursor dispatchCode origin s 0x18db) :
    ∃ t, Cursor dispatchCode origin t (if cond s 4 then 0x199b else 0x18e1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x199b else 0x18e1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018db) (jcc_rel32_effect_step 0x1000018db 4 0xba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018db) (jcc_rel32_effect_exact 0x1000018db 4 0xba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x199b else pcAt 0x18e1) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at18e1 (h : Cursor dispatchCode origin s 0x18e1) :
    ∃ t, Cursor dispatchCode origin t 0x18e4 ∧
      gpr t = gpr s ∧
      cond t 15 = !decide ((dword s 3).toInt ≤ 0x2) := by
  obtain ⟨t,go,e⟩ := exec h 0x18e4
    (cmp_r32_imm8_effect_step 0x1000018e1 0xfb 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000018e1 0xfb 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    rfl

private theorem at18e4 [DataModel σ] (h : Cursor dispatchCode origin s 0x18e4) :
    ∃ t, Cursor dispatchCode origin t (if cond s 15 then 0x19b3 else 0x18ea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 15 then 0x19b3 else 0x18ea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018e4) (jcc_rel32_effect_step 0x1000018e4 15 0xc9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018e4) (jcc_rel32_effect_exact 0x1000018e4 15 0xc9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 15 then pcAt 0x19b3 else pcAt 0x18ea) = _; cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at18ea (h : Cursor dispatchCode origin s 0x18ea) :
    ∃ t, Cursor dispatchCode origin t 0x18ec ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x18ec
    (test_r32_r32_effect_step 0x1000018ea 0xdb (by decide))
    (test_r32_r32_effect_exact 0x1000018ea 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 3 &&& dword s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at18ec [DataModel σ] (h : Cursor dispatchCode origin s 0x18ec) :
    ∃ t, Cursor dispatchCode origin t (if cond s 4 then 0x1a2f else 0x18f2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x1a2f else 0x18f2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018ec) (jcc_rel32_effect_step 0x1000018ec 4 0x13d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018ec) (jcc_rel32_effect_exact 0x1000018ec 4 0x13d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1a2f else pcAt 0x18f2) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at18f2 (h : Cursor dispatchCode origin s 0x18f2) :
    ∃ t, Cursor dispatchCode origin t 0x18f5 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x18f5
    (cmp_r32_imm8_effect_step 0x1000018f2 0xfb 0x1 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000018f2 0xfb 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at18f5 [DataModel σ] (h : Cursor dispatchCode origin s 0x18f5) :
    ∃ t, Cursor dispatchCode origin t (if cond s 4 then 0x1d87 else 0x18fb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x1d87 else 0x18fb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018f5) (jcc_rel32_effect_step 0x1000018f5 4 0x48c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018f5) (jcc_rel32_effect_exact 0x1000018f5 4 0x48c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1d87 else pcAt 0x18fb) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at18fb (h : Cursor dispatchCode origin s 0x18fb) :
    ∃ t, Cursor dispatchCode origin t 0x18fe ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 3 == 0x2) := by
  obtain ⟨t,go,e⟩ := exec h 0x18fe
    (cmp_r32_imm8_effect_step 0x1000018fb 0xfb 0x2 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000018fb 0xfb 0x2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at18fe [DataModel σ] (h : Cursor dispatchCode origin s 0x18fe) :
    ∃ t, Cursor dispatchCode origin t (if cond s 5 then 0x1c35 else 0x1904) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x1c35 else 0x1904)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018fe) (jcc_rel32_effect_step 0x1000018fe 5 0x331) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018fe) (jcc_rel32_effect_exact 0x1000018fe 5 0x331) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1c35 else pcAt 0x1904) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at199b (h : Cursor dispatchCode origin s 0x199b) :
    ∃ t, Cursor dispatchCode origin t 0x19a2 ∧
      gpr t = setReg (gpr s) 7 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := exec h 0x19a2
    (lea_r64_effect_step 0x10000199b 0x48 (by decide) 7 (.rip 0xa65e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000199b 0x48 (by decide) 7 (.rip 0xa65e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at19a2 (h : Cursor dispatchCode origin s 0x19a2) :
    ∃ t, Cursor dispatchCode origin t 0x19a9 ∧
      gpr t = setReg (gpr s) 6 (0x100003243) := by
  obtain ⟨t,go,e⟩ := exec h 0x19a9
    (lea_r64_effect_step 0x1000019a2 0x48 (by decide) 6 (.rip 0x189a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019a2 0x48 (by decide) 6 (.rip 0x189a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at19b3 (h : Cursor dispatchCode origin s 0x19b3) :
    ∃ t, Cursor dispatchCode origin t 0x19b6 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 0x3) := by
  obtain ⟨t,go,e⟩ := exec h 0x19b6
    (cmp_r32_imm8_effect_step 0x1000019b3 0xfb 0x3 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000019b3 0xfb 0x3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x3 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at19b6 [DataModel σ] (h : Cursor dispatchCode origin s 0x19b6) :
    ∃ t, Cursor dispatchCode origin t (if cond s 4 then 0x1b4c else 0x19bc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x1b4c else 0x19bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019b6) (jcc_rel32_effect_step 0x1000019b6 4 0x190) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019b6) (jcc_rel32_effect_exact 0x1000019b6 4 0x190) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1b4c else pcAt 0x19bc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at19bc (h : Cursor dispatchCode origin s 0x19bc) :
    ∃ t, Cursor dispatchCode origin t 0x19bf ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 3 == 0x4) := by
  obtain ⟨t,go,e⟩ := exec h 0x19bf
    (cmp_r32_imm8_effect_step 0x1000019bc 0xfb 0x4 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000019bc 0xfb 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at19bf [DataModel σ] (h : Cursor dispatchCode origin s 0x19bf) :
    ∃ t, Cursor dispatchCode origin t (if cond s 4 then 0x1e7f else 0x19c5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x1e7f else 0x19c5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019bf) (jcc_rel32_effect_step 0x1000019bf 4 0x4ba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019bf) (jcc_rel32_effect_exact 0x1000019bf 4 0x4ba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1e7f else pcAt 0x19c5) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at19c5 (h : Cursor dispatchCode origin s 0x19c5) :
    ∃ t, Cursor dispatchCode origin t 0x19c8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 3 == 0x5) := by
  obtain ⟨t,go,e⟩ := exec h 0x19c8
    (cmp_r32_imm8_effect_step 0x1000019c5 0xfb 0x5 (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x1000019c5 0xfb 0x5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) 0x5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at19c8 [DataModel σ] (h : Cursor dispatchCode origin s 0x19c8) :
    ∃ t, Cursor dispatchCode origin t (if cond s 5 then 0x1c35 else 0x19ce) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x1c35 else 0x19ce)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019c8) (jcc_rel32_effect_step 0x1000019c8 5 0x267) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019c8) (jcc_rel32_effect_exact 0x1000019c8 5 0x267) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1c35 else pcAt 0x19ce) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at21db (h : ToolsTrace.Cursor installCode origin s 0x21db) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21de ∧
      gpr t = setReg (gpr s) 8 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21de
    (mov_r64_r64_effect_step 0x1000021db 0x49 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021db 0x49 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem at21de (h : ToolsTrace.Cursor installCode origin s 0x21de) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21e1 ∧
      gpr t = setReg (gpr s) 9 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21e1
    (mov_r64_r64_effect_step 0x1000021de 0x49 0xd1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021de 0x49 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem at21e1 (h : ToolsTrace.Cursor installCode origin s 0x21e1) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21e3 ∧
      gpr t = setReg (gpr s) 3 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21e3
    (mov_r32_r32_effect_step 0x1000021e1 0xf3 (by decide))
    (mov_r32_r32_effect_exact 0x1000021e1 0xf3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at21e3 (h : ToolsTrace.Cursor installCode origin s 0x21e3) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21e8 ∧
      gpr t = setReg (gpr s) 6 (0x241) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21e8
    (mov_r32_imm32_effect_step 0x1000021e3 0xbe (by decide) 0x241)
    (mov_r32_imm32_effect_exact 0x1000021e3 0xbe (by decide) 0x241)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at21e8 (h : ToolsTrace.Cursor installCode origin s 0x21e8) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21ed ∧
      gpr t = setReg (gpr s) 0 (0x4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21ed
    (mov_r32_imm32_effect_step 0x1000021e8 0xb8 (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x1000021e8 0xb8 (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at21ed (h : ToolsTrace.Cursor installCode origin s 0x21ed) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21f0 ∧
      gpr t = setReg (gpr s) 2 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21f0
    (mov_r64_r64_effect_step 0x1000021ed 0x48 0xda (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021ed 0x48 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at21f2 (h : ToolsTrace.Cursor installCode origin s 0x21f2) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21f5 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21f5
    (xor_r32_r32_rex_effect_step 0x1000021f2 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000021f2 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem at21f5 (h : ToolsTrace.Cursor installCode origin s 0x21f5) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21f8 ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21f8
    (test_r64_r64_effect_step 0x1000021f5 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000021f5 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at21f8 [DataModel σ] (h : ToolsTrace.Cursor installCode origin s 0x21f8) :
    ∃ t, ToolsTrace.Cursor installCode origin t (if cond s 8 then 0x223f else 0x21fa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x223f else 0x21fa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000021f8) (jcc_rel8_effect_step 0x1000021f8 8 0x45) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000021f8) (jcc_rel8_effect_exact 0x1000021f8 8 0x45) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x223f else pcAt 0x21fa) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at21fa (h : ToolsTrace.Cursor installCode origin s 0x21fa) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x21fd ∧
      gpr t = setReg (gpr s) 14 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21fd
    (mov_r64_r64_effect_step 0x1000021fa 0x49 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021fa 0x49 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem at21fd (h : ToolsTrace.Cursor installCode origin s 0x21fd) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2200 ∧
      gpr t = setReg (gpr s) 12 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2200
    (mov_r64_r64_effect_step 0x1000021fd 0x49 0xc4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000021fd 0x49 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at2200 (h : ToolsTrace.Cursor installCode origin s 0x2200) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2203 ∧
      gpr t = setReg (gpr s) 7 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2203
    (mov_r64_r64_effect_step 0x100002200 0x48 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002200 0x48 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at2203 (h : ToolsTrace.Cursor installCode origin s 0x2203) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2206 ∧
      gpr t = setReg (gpr s) 6 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2206
    (mov_r64_r64_effect_step 0x100002203 0x4c 0xce (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002203 0x4c 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at2206 (h : ToolsTrace.Cursor installCode origin s 0x2206) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2209 ∧
      gpr t = setReg (gpr s) 2 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2209
    (mov_r64_r64_effect_step 0x100002206 0x4c 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002206 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem call2209_traced [DataModel σ] [StackModel σ] (h : Binary.Site installCode s 0x2209)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1030 (pcAt 0x220e) :=
  ToolsTrace.direct h room 0x1030 0x220e 0xffffee22 rfl rfl rfl rfl (by decide)

private theorem at220e (h : ToolsTrace.Cursor installCode origin s 0x220e) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2211 ∧
      gpr t = setReg (gpr s) 2 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2211
    (mov_r64_r64_effect_step 0x10000220e 0x48 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000220e 0x48 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at2211 (h : ToolsTrace.Cursor installCode origin s 0x2211) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2216 ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2216
    (mov_r32_imm32_effect_step 0x100002211 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100002211 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at2216 (h : ToolsTrace.Cursor installCode origin s 0x2216) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2219 ∧
      gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2219
    (mov_r64_r64_effect_step 0x100002216 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002216 0x4c 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at221b (h : ToolsTrace.Cursor installCode origin s 0x221b) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x221e ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 2).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x221e
    (test_r64_r64_effect_step 0x10000221b 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000221b 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (gpr s 2 &&& gpr s 2).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at221e [DataModel σ] (h : ToolsTrace.Cursor installCode origin s 0x221e) :
    ∃ t, ToolsTrace.Cursor installCode origin t (if cond s 8 then 0x223f else 0x2220) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x223f else 0x2220)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000221e) (jcc_rel8_effect_step 0x10000221e 8 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000221e) (jcc_rel8_effect_exact 0x10000221e 8 0x1f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x223f else pcAt 0x2220) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at2220 (h : ToolsTrace.Cursor installCode origin s 0x2220) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2223 ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2223
    (test_r64_r64_effect_step 0x100002220 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100002220 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at2223 [DataModel σ] (h : ToolsTrace.Cursor installCode origin s 0x2223) :
    ∃ t, ToolsTrace.Cursor installCode origin t (if cond s 8 then 0x223f else 0x2225) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x223f else 0x2225)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100002223) (jcc_rel8_effect_step 0x100002223 8 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100002223) (jcc_rel8_effect_exact 0x100002223 8 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x223f else pcAt 0x2225) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at2225 (h : ToolsTrace.Cursor installCode origin s 0x2225) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x222a ∧
      gpr t = setReg (gpr s) 7 (0xa) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x222a
    (mov_r32_imm32_effect_step 0x100002225 0xbf (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x100002225 0xbf (by decide) 0xa)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at222a (h : ToolsTrace.Cursor installCode origin s 0x222a) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x222d ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x222d
    (mov_r64_r64_effect_step 0x10000222a 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000222a 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at222d (h : ToolsTrace.Cursor installCode origin s 0x222d) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x2230 ∧
      gpr t = setReg (gpr s) 2 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2230
    (mov_r64_r64_effect_step 0x10000222d 0x48 0xda (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000222d 0x48 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem call2230_traced [DataModel σ] [StackModel σ] (h : Binary.Site installCode s 0x2230)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x2235) :=
  ToolsTrace.direct h room 0x2250 0x2235 0x1b rfl rfl rfl rfl (by decide)

theorem at2251 (h : ToolsTrace.Cursor wrapperCode origin s 0x2251) :
    ∃ t, ToolsTrace.Cursor wrapperCode origin t 0x2254 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2254
    (mov_r64_r64_effect_step 0x100002251 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002251 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at2254 (h : ToolsTrace.Cursor wrapperCode origin s 0x2254) :
    ∃ t, ToolsTrace.Cursor wrapperCode origin t 0x2257 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2257
    (mov_r64_r64_effect_step 0x100002254 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002254 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at2257 (h : ToolsTrace.Cursor wrapperCode origin s 0x2257) :
    ∃ t, ToolsTrace.Cursor wrapperCode origin t 0x225a ∧
      gpr t = setReg (gpr s) 7 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x225a
    (mov_r64_r64_effect_step 0x100002257 0x48 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002257 0x48 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at225a (h : ToolsTrace.Cursor wrapperCode origin s 0x225a) :
    ∃ t, ToolsTrace.Cursor wrapperCode origin t 0x225d ∧
      gpr t = setReg (gpr s) 6 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x225d
    (mov_r64_r64_effect_step 0x10000225a 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000225a 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

open _root_.JobChannel.Harness (Tool)

def target : Tool → Nat
  | .listDir => 0x1a2f
  | .readFile => 0x1d87
  | .writeFile => 0x1904
  | .stat => 0x1b4c
  | .chmod => 0x1e7f
  | .rename => 0x19ce
  | .run => 0x1c35

theorem parserGate [DataModel σ] (p : Binary.Site dispatchCode s 0x18d9) :
    ∃ t, Cursor dispatchCode s t (if dword s 0 = 0 then 0x199b else 0x18e1) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,z⟩ := at18d9 p.start
  obtain ⟨t,pt,et⟩ := at18db pa
  simp only [z,beq_iff_eq] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem selectTool [DataModel σ] (p : Binary.Site dispatchCode s 0x18d9)
    (tool : Tool) (ok : dword s 0 ≠ 0)
    (tag : dword s 3 = BitVec.ofNat 32 tool.tag.toNat) :
    ∃ t, Cursor dispatchCode s t (target tool) ∧ gpr t = gpr s := by
  obtain ⟨u,pu,eu⟩ := parserGate p
  rw [ite_eq_right ok] at pu
  have saved : dword u 3 = BitVec.ofNat 32 tool.tag.toNat := by
    rw [dword,eu]; exact tag
  cases tool
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x18ea at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 0 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at18ea pb
    obtain ⟨d,pd,ed⟩ := at18ec pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x1a2f at pd
    have rd := ed.trans ec
    exact ⟨d,pd,rd.trans (rb.trans (eu))⟩
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x18ea at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 1 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at18ea pb
    obtain ⟨d,pd,ed⟩ := at18ec pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x18f2 at pd
    have rd := ed.trans ec
    have td : dword d 3 = 1 := by rw [dword,rd]; exact tb
    obtain ⟨e,pe,ee,fe⟩ := at18f2 pd
    obtain ⟨f,pf,ef⟩ := at18f5 pe
    rw [fe,td] at pf
    change Cursor dispatchCode s f 0x1d87 at pf
    have rf := ef.trans ee
    exact ⟨f,pf,rf.trans (rd.trans (rb.trans (eu)))⟩
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x18ea at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 2 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at18ea pb
    obtain ⟨d,pd,ed⟩ := at18ec pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x18f2 at pd
    have rd := ed.trans ec
    have td : dword d 3 = 2 := by rw [dword,rd]; exact tb
    obtain ⟨e,pe,ee,fe⟩ := at18f2 pd
    obtain ⟨f,pf,ef⟩ := at18f5 pe
    rw [fe,td] at pf
    change Cursor dispatchCode s f 0x18fb at pf
    have rf := ef.trans ee
    have tf : dword f 3 = 2 := by rw [dword,rf]; exact td
    obtain ⟨g,pg,eg,fg⟩ := at18fb pf
    obtain ⟨h,ph,eh⟩ := at18fe pg
    rw [fg,tf] at ph
    change Cursor dispatchCode s h 0x1904 at ph
    have rh := eh.trans eg
    exact ⟨h,ph,rh.trans (rf.trans (rd.trans (rb.trans (eu))))⟩
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x19b3 at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 3 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at19b3 pb
    obtain ⟨d,pd,ed⟩ := at19b6 pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x1b4c at pd
    have rd := ed.trans ec
    exact ⟨d,pd,rd.trans (rb.trans (eu))⟩
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x19b3 at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 4 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at19b3 pb
    obtain ⟨d,pd,ed⟩ := at19b6 pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x19bc at pd
    have rd := ed.trans ec
    have td : dword d 3 = 4 := by rw [dword,rd]; exact tb
    obtain ⟨e,pe,ee,fe⟩ := at19bc pd
    obtain ⟨f,pf,ef⟩ := at19bf pe
    rw [fe,td] at pf
    change Cursor dispatchCode s f 0x1e7f at pf
    have rf := ef.trans ee
    exact ⟨f,pf,rf.trans (rd.trans (rb.trans (eu)))⟩
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x19b3 at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 5 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at19b3 pb
    obtain ⟨d,pd,ed⟩ := at19b6 pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x19bc at pd
    have rd := ed.trans ec
    have td : dword d 3 = 5 := by rw [dword,rd]; exact tb
    obtain ⟨e,pe,ee,fe⟩ := at19bc pd
    obtain ⟨f,pf,ef⟩ := at19bf pe
    rw [fe,td] at pf
    change Cursor dispatchCode s f 0x19c5 at pf
    have rf := ef.trans ee
    have tf : dword f 3 = 5 := by rw [dword,rf]; exact td
    obtain ⟨g,pg,eg,fg⟩ := at19c5 pf
    obtain ⟨h,ph,eh⟩ := at19c8 pg
    rw [fg,tf] at ph
    change Cursor dispatchCode s h 0x19ce at ph
    have rh := eh.trans eg
    exact ⟨h,ph,rh.trans (rf.trans (rd.trans (rb.trans (eu))))⟩
  · obtain ⟨a,pa,ea,fa⟩ := at18e1 pu
    obtain ⟨b,pb,eb⟩ := at18e4 pa
    rw [fa,saved] at pb
    change Cursor dispatchCode s b 0x19b3 at pb
    have rb := eb.trans ea
    have tb : dword b 3 = 6 := by rw [dword,rb]; exact saved
    obtain ⟨c,pc,ec,fc⟩ := at19b3 pb
    obtain ⟨d,pd,ed⟩ := at19b6 pc
    rw [fc,tb] at pd
    change Cursor dispatchCode s d 0x19bc at pd
    have rd := ed.trans ec
    have td : dword d 3 = 6 := by rw [dword,rd]; exact tb
    obtain ⟨e,pe,ee,fe⟩ := at19bc pd
    obtain ⟨f,pf,ef⟩ := at19bf pe
    rw [fe,td] at pf
    change Cursor dispatchCode s f 0x19c5 at pf
    have rf := ef.trans ee
    have tf : dword f 3 = 6 := by rw [dword,rf]; exact td
    obtain ⟨g,pg,eg,fg⟩ := at19c5 pf
    obtain ⟨h,ph,eh⟩ := at19c8 pg
    rw [fg,tf] at ph
    change Cursor dispatchCode s h 0x1c35 at ph
    have rh := eh.trans eg
    exact ⟨h,ph,rh.trans (rf.trans (rd.trans (rb.trans (eu))))⟩

theorem parserCallRegs (p : Binary.Site dispatchCode s 0x18b4) :
    ∃ t, Cursor dispatchCode s t 0x18d4 ∧
      gpr t 7 = gpr s 7 ∧
      gpr t 6 = 0x10001c0d0 ∧
      gpr t 2 = (dword s 6).setWidth 64 ∧
      gpr t 1 = 0x10002c0d0 ∧
      gpr t 8 = 0x100040220 ∧
      gpr t 9 = 0x100030210 ∧
      gpr t 3 = (dword s 7).setWidth 64 ∧
      stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := at18b4 p.start
  obtain ⟨b,pb,eb⟩ := at18b6 pa
  obtain ⟨c,pc,ec⟩ := at18b8 pb
  obtain ⟨d,pd,ed⟩ := at18bf pc
  obtain ⟨e,pe,ee⟩ := at18c6 pd
  obtain ⟨f,pf,ef⟩ := at18cd pe
  refine ⟨f,pf,?_⟩
  have sp : gpr f 4 = gpr s 4 := by rw [ef,ee,ed,ec,eb,ea]; rfl
  simp only [dword,ef,ee,ed,ec,eb,ea,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,sp⟩

theorem invalidArgs (p : Binary.Site dispatchCode s 0x199b) :
    ∃ t, Cursor dispatchCode s t 0x19a9 ∧
      gpr t 7 = 0x10000c000 ∧
      gpr t 6 = 0x100003243 := by
  obtain ⟨a,pa,ea⟩ := at199b p.start
  obtain ⟨b,pb,eb⟩ := at19a2 pa
  refine ⟨b,pb,?_⟩
  simp only [eb,ea,setReg]
  exact ⟨rfl,rfl⟩

theorem openInstall_traced (p : Binary.Site installCode s 0x21db) :
    ∃ t, ToolsTrace.Cursor installCode s t 0x21f0 ∧
      gpr t 0 = 4 ∧
      gpr t 7 = gpr s 7 ∧
      gpr t 6 = 0x241 ∧
      gpr t 2 = (dword s 6).setWidth 64 ∧
      gpr t 8 = gpr s 1 ∧
      gpr t 9 = gpr s 2 ∧
      gpr t 3 = (dword s 6).setWidth 64 ∧
      ∀ r ∈ ([4,5,12,13,14,15] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a,pa,ea⟩ := at21db p.tracked
  obtain ⟨b,pb,eb⟩ := at21de pa
  obtain ⟨c,pc,ec⟩ := at21e1 pb
  obtain ⟨d,pd,ed⟩ := at21e3 pc
  obtain ⟨e,pe,ee⟩ := at21e8 pd
  obtain ⟨f,pf,ef⟩ := at21ed pe
  refine ⟨f,pf,?_⟩
  simp only [dword,ef,ee,ed,ec,eb,ea,setReg]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem writeInstall_traced (p : Binary.Site installCode s 0x21fa) :
    ∃ t, ToolsTrace.Cursor installCode s t 0x2209 ∧
      gpr t 7 = gpr s 0 ∧
      gpr t 6 = gpr s 9 ∧
      gpr t 2 = gpr s 8 ∧
      gpr t 12 = gpr s 0 ∧
      gpr t 14 = gpr s 7 ∧
      ∀ r ∈ ([3,4,5,13,15] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a,pa,ea⟩ := at21fa p.tracked
  obtain ⟨b,pb,eb⟩ := at21fd pa
  obtain ⟨c,pc,ec⟩ := at2200 pb
  obtain ⟨d,pd,ed⟩ := at2203 pc
  obtain ⟨e,pe,ee⟩ := at2206 pd
  refine ⟨e,pe,?_⟩
  simp only [ee,ed,ec,eb,ea,setReg]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem closeInstall_traced (p : Binary.Site installCode s 0x220e) :
    ∃ t, ToolsTrace.Cursor installCode s t 0x2219 ∧
      gpr t 0 = 5 ∧
      gpr t 7 = gpr s 12 ∧
      gpr t 2 = gpr s 0 ∧
      ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a,pa,ea⟩ := at220e p.tracked
  obtain ⟨b,pb,eb⟩ := at2211 pa
  obtain ⟨c,pc,ec⟩ := at2216 pb
  refine ⟨c,pc,?_⟩
  simp only [ec,eb,ea,setReg]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem chmodInstall_traced (p : Binary.Site installCode s 0x2225) :
    ∃ t, ToolsTrace.Cursor installCode s t 0x2230 ∧
      gpr t 7 = 10 ∧
      gpr t 6 = gpr s 14 ∧
      gpr t 2 = gpr s 3 ∧
      ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a,pa,ea⟩ := at2225 p.tracked
  obtain ⟨b,pb,eb⟩ := at222a pa
  obtain ⟨c,pc,ec⟩ := at222d pb
  refine ⟨c,pc,?_⟩
  simp only [ec,eb,ea,setReg]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem denied [DataModel σ] (p : Binary.Site dispatchCode s 0x18d9)
    (bad : dword s 0 = 0) :
    ∃ t, Cursor dispatchCode s t 0x19a9 ∧
      gpr t 7 = 0x10000c000 ∧ gpr t 6 = 0x100003243 := by
  obtain ⟨a,pa,_⟩ := parserGate p
  rw [ite_eq_left bad] at pa
  obtain ⟨t,pt,args⟩ := invalidArgs pa.toSite
  exact ⟨t,pa.join pt,args⟩

theorem afterOpen_traced [DataModel σ] (p : Binary.Site installCode s 0x21f2) :
    ∃ t, ToolsTrace.Cursor installCode s t (if (gpr s 0).msb then 0x223f else 0x21fa) ∧
      gpr t 15 = 0 ∧ Keep s t [15] := by
  obtain ⟨a,pa,ea⟩ := at21f2 p.tracked
  obtain ⟨b,pb,eb,test⟩ := at21f5 pa
  obtain ⟨t,pt,et⟩ := at21f8 pb
  have same : gpr a 0 = gpr s 0 := by rw [ea]; rfl
  rw [test,same] at pt
  refine ⟨t,pt,?_,?_⟩
  · rw [et,eb,ea,BitVec.xor_self]; rfl
  · intro j ok
    simp only [List.mem_singleton] at ok
    rw [et,eb,ea]
    simp only [setReg,ok,↓reduceIte]

theorem afterClose_traced [DataModel σ] (p : Binary.Site installCode s 0x221b) :
    ∃ t, ToolsTrace.Cursor installCode s t
      (if (gpr s 2).msb || (gpr s 0).msb then 0x223f else 0x2225) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,write⟩ := at221b p.tracked
  obtain ⟨b,pb,eb⟩ := at221e pa
  rw [write] at pb
  cases bad : (gpr s 2).msb
  · rw [bad] at pb
    obtain ⟨c,pc,ec,close⟩ := at2220 pb
    obtain ⟨t,pt,et⟩ := at2223 pc
    rw [close,eb,ea] at pt
    simp only [Bool.false_or]
    exact ⟨t,pt,et.trans (ec.trans (eb.trans ea))⟩
  · rw [bad] at pb
    exact ⟨b,pb,eb.trans ea⟩

theorem afterClose [DataModel σ] (p : Binary.Site installCode s 0x221b) :
    ∃ t, Cursor installCode s t
      (if (gpr s 2).msb || (gpr s 0).msb then 0x223f else 0x2225) ∧
      gpr t = gpr s := by
  obtain ⟨t,h,rest⟩ := afterClose_traced p
  exact ⟨t,h.forget,rest⟩

omit [Bindings] in
theorem modeBounds (v : Word) :
    (v + (-5#64)).toNat < 0xfffffffffffffffc ↔ ¬ (0 < v.toNat ∧ v.toNat ≤ 4) := by
  rw [BitVec.toNat_add,show (-5#64).toNat = 18446744073709551611 by decide]
  have := v.isLt
  omega

def goodMode (len : Word) (first : BitVec 8) : Prop :=
  0 < len.toNat ∧ len.toNat ≤ 4 ∧ (len = 4 → first = 48)

instance (len : Word) (first : BitVec 8) : Decidable (goodMode len first) := by
  unfold goodMode
  infer_instance

omit [Bindings] in
theorem octalArithmetic (w : Word) :
    (((w + (-56#64)).setWidth 32).setWidth 64 |>.setWidth 8).toNat ≤ 247 ↔
      ¬ (48 ≤ (w.setWidth 8).toNat ∧ (w.setWidth 8).toNat ≤ 55) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),BitVec.setWidth_add _ _ (by decide)]
  exact (show ∀ b : BitVec 8, (b + 200).toNat ≤ 247 ↔
    ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 55) by decide) _

open _root_.JobChannel.Harness (Frame Outcome Transfer)
open _root_.JobChannel.Harness.Workspace (Choices Request)
open _root_.JobChannel.Harness.Tools (Action)

inductive Copies (nr : Word) : Bytes → List Outcome → List Outcome → Prop
  | done (rest : List Outcome) : Copies nr [] rest rest
  | park {b : Bytes} {rs rest : List Outcome} (live : b ≠ [])
      (tail : Copies nr b rs rest) : Copies nr b (.park :: rs) rest
  | copied {b : Bytes} {rs rest : List Outcome} (live : b ≠ [])
      (cpu : X86.State σ) (ptr : Word) (arg : Issued cpu nr ptr b.length)
      (bytes : nr = 1 → Resident cpu.external ptr b)
      (v : Word) (pos : 0 < v.toInt) (bounded : v.toInt.toNat ≤ (gpr cpu 2).toNat)
      (tail : Copies nr (b.drop v.toInt.toNat) rs rest) :
      Copies nr b (.returned v.toInt :: rs) rest

theorem copied_exact {nr : Word} {b : Bytes} {rs rest : List Outcome}
    (h : Copies (σ := σ) nr b rs rest) :
    Harness.transfer b rs = ⟨b,[],.complete,rest⟩ := by
  induction h with
  | done => exact Harness.transfer_empty _
  | park live _ ih => rw [Harness.park_preserves live,ih]
  | @copied b rs rest live cpu ptr arg _ v pos bounded _ ih =>
    rw [arg.length,natWord (by omega)] at bounded
    have good : 0 < v.toInt ∧ v.toInt.toNat ≤ Harness.count b := ⟨pos,bounded⟩
    simp [Harness.transfer,live,good,ih]

structure FrameIO (nr : Word) (f : Frame) (outcomes rest : List Outcome) : Prop where
  split : ∃ more, Copies (σ := σ) nr f.header outcomes more ∧
    Copies (σ := σ) nr f.body more rest

theorem sent_exact {f : Frame} {outcomes rest : List Outcome}
    (h : FrameIO (σ := σ) 1 f outcomes rest) :
    Harness.send f outcomes = ⟨f.bytes,[],.complete,rest⟩ := by
  obtain ⟨more,first,second⟩ := h.split
  rw [Harness.send,copied_exact first]
  simp only [↓reduceIte,copied_exact second]
  rfl

def attempted (a : Option Action) (c : Choices) : Frame :=
  sanitize (a.any (fun op => Harness.Workspace.succeeded op c))
    (decide (Harness.resultMax < c.output.length)) c.output

def observed (i : Nat) (f : Frame) (a : Option Action) (c : Choices) : List Request :=
  let middle := match a with
    | none => []
    | some op =>
        (Harness.Workspace.invoke op c).map (.direct i) ++
        if Harness.Workspace.launched op c then
          c.children.map (fun x => .child i x.1 x.2) else []
  .start i f :: middle ++ [.result i (attempted a c) (Harness.send (attempted a c) c.outcomes)]

omit [Bindings] in
theorem attempted_eq (f : Frame) (c : Choices) :
    attempted (Harness.Tools.prepare f) c = Harness.Workspace.reply f c := by
  unfold attempted sanitize Harness.Workspace.reply
  by_cases size : c.output.length ≤ Harness.resultMax
  · have le := Nat.not_lt.mpr size
    cases text : Harness.text c.output <;> simp [size,le,resultTag]
  · have lt := Nat.lt_of_not_ge size
    simp [lt,size]

omit [Bindings] in
theorem observed_eq (i : Nat) (f : Frame) (c : Choices) :
    observed i f (Harness.Tools.prepare f) c = Harness.Workspace.block i f c := by
  unfold observed Harness.Workspace.block Harness.Workspace.effects
  rw [attempted_eq]
  rfl

omit [Bindings] in
theorem rejectedEffects (i : Nat) (f : Frame) (c : Choices)
    (denied' : Harness.Tools.prepare f = none) :
    Harness.Workspace.effects i f c = [] := by
  rw [Harness.Workspace.effects,denied']

omit [Bindings] in
private theorem tagInverse (b : UInt8) (tool : Tool) (h : Tool.fromTag b = some tool) :
    b = tool.tag := by
  have all : ∀ x : UInt8, (Tool.fromTag x).map Tool.tag = some x ∨ Tool.fromTag x = none := by
    decide +kernel
  have eq := all b
  rw [h] at eq
  exact (Option.some.inj (eq.resolve_right (by simp))).symm

structure ParserReturn (s : X86.State σ) (f : Frame) : Prop where
  pos : Binary.Site dispatchCode s 0x18d9
  saved : dword s 3 = BitVec.ofNat 32 f.tag.toNat
  contract : dword s 0 = 0 ↔ Harness.Tools.prepare f = none

def Selection (s : X86.State σ) (f : Frame) : Prop :=
  match Harness.Tools.prepare f with
  | none => ∃ t, Cursor dispatchCode s t 0x19a9 ∧ gpr t 7 = 0x10000c000 ∧
      gpr t 6 = 0x100003243
  | some a => Harness.Tools.ValidAction f a ∧ f.tag = a.tool.tag ∧
      ∃ t, Cursor dispatchCode s t (target a.tool) ∧ gpr t = gpr s

theorem selected [DataModel σ] {f : Frame} (h : ParserReturn s f) : Selection s f := by
  unfold Selection
  cases parse : Harness.Tools.prepare f with
  | none => exact denied h.pos (h.contract.mpr parse)
  | some a =>
    have ok := Harness.Tools.prepare_safe parse
    have tag := tagInverse f.tag a.tool ok.tool
    have nonzero : dword s 0 ≠ 0 := fun eq => by
      have bad := h.contract.mp eq
      rw [parse] at bad
      contradiction
    exact ⟨ok,tag,selectTool h.pos a.tool nonzero (by rw [h.saved,tag])⟩

structure Turn [DataModel σ] (r : ReplyHead) (args : Bytes) (c : Choices)
    (head gate result : X86.State σ) (reads unread unsent : List Outcome) : Prop where
  read : FrameIO (σ := σ) 0 ⟨r.tag,args⟩ reads unread
  size : args.length = r.size
  continued : afterHeader r = 0x10a
  pos : Binary.Site inputCode head 0xe4
  resident : Resident head.external (headerAddr head) r.bytes
  tagAccess : DataReadable head (headerAddr head) 1
  sizeAccess : DataReadable head (bump (headerAddr head) 1) 4
  parser : ParserReturn gate ⟨r.tag,args⟩
  arguments : Resident gate.external 0x10001c0d0 args
  denial : Harness.Tools.prepare ⟨r.tag,args⟩ = none →
    c.output = Harness.literal "tools: invalid arguments or path denied"
  output : HeaderSpace result (attempted (Harness.Tools.prepare ⟨r.tag,args⟩) c).body.length
  outcome : resultTag (dword result 0 != 0) =
    (attempted (Harness.Tools.prepare ⟨r.tag,args⟩) c).tag
  write : FrameIO (σ := σ) 1 (attempted (Harness.Tools.prepare ⟨r.tag,args⟩) c) c.outcomes unsent

theorem toolsElf_turn_refines_dispatch [DataModel σ] [Separate σ]
    {r : ReplyHead} {args : Bytes} {c : Choices}
    {head gate result : X86.State σ} {reads unread unsent : List Outcome}
    (h : Turn r args c head gate result reads unread unsent)
    (i k : Nat) (tail : Bytes) :
    let f : Frame := ⟨r.tag,args⟩
    let reply := Harness.Workspace.reply f c
    f.ok .command ∧
    (∃ t, Cursor inputCode head t 0x10a ∧ gpr t 15 = word args.length) ∧
    Harness.drain .command (k+1) (r.bytes ++ args ++ tail) = f :: Harness.drain .command k tail ∧
    (∀ g : Frame, ∀ rest, g.ok .command → r.bytes ++ args ++ tail = g.bytes ++ rest →
      f = g ∧ tail = rest) ∧
    Resident gate.external 0x10001c0d0 args ∧ Selection gate f ∧
    (Harness.Tools.prepare f = none → Harness.Workspace.effects i f c = [] ∧
      reply = ⟨0x81,Harness.literal "tools: invalid arguments or path denied"⟩) ∧
    (∃ t, LocalPath outputCode result t ∧ t.RIP = pcAt 0x224 ∧
      Resident t.external (headerAddr result) reply.header) ∧
    Harness.send reply c.outcomes = ⟨reply.bytes,[],.complete,unsent⟩ ∧
    observed i f (Harness.Tools.prepare f) c = Harness.Workspace.block i f c := by
  let f : Frame := ⟨r.tag,args⟩
  have accepted := (headerDecision r).mp h.continued
  have good : f.ok .command := by
    change Harness.Pipe.command.accepts r.tag args.length = true
    rw [h.size]; exact accepted
  have tag : r.tag < 7 := (of_decide_eq_true accepted).1
  have same : r.bytes ++ args = f.bytes := by
    change r.tag :: le32 r.size ++ args = r.tag :: le32 args.length ++ args
    rw [h.size]
  obtain ⟨a,pa,regs⟩ := checkHeader h.pos r h.resident h.tagAccess h.sizeAccess
  rw [h.continued] at pa
  obtain ⟨b,pb,ip,bytes⟩ := buildHeader h.output
  rw [h.outcome,attempted_eq] at bytes
  have sent := sent_exact h.write
  rw [attempted_eq] at sent
  refine ⟨good,⟨a,pa,by rw [h.size]; exact (regs tag).1⟩,?_,?_,h.arguments,
    selected h.parser,?_,⟨b,pb,ip,bytes⟩,sent,observed_eq ..⟩
  · rw [same,Harness.drain,Harness.parse_encoded good]
  · intro g rest valid eq
    rw [same] at eq
    exact Harness.encoding_unique good valid eq
  · intro bad
    refine ⟨rejectedEffects i f c bad,?_⟩
    change Harness.Workspace.reply f c = _
    rw [← attempted_eq,bad]
    unfold attempted
    rw [h.denial bad]
    rfl

end JobChannel.HTTPS.Agent.ToolsElf
