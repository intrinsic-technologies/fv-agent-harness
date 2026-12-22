import Harness.Proofs.ServiceLaunchTrace
import Harness.Proofs.Broker.Context
import X86Proofs.Lift.Footprint
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Bt.Generated.RR.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem at18e5 (h : StartupCursor origin s 0x18e5) :
    ∃ t, StartupCursor origin t 0x18e8 ∧
      gpr t = setReg (gpr s) 2 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18e8
    (mov_r64_r64_effect_step 0x1000018e5 0x48 0xfa (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000018e5 0x48 0xfa (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at18e8 [DataModel σ] (h : StartupCursor origin s 0x18e8)
    (read : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, StartupCursor origin t 0x18ea ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external (gpr s 6 + 0) 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18ea
    (mov_r8_m8_effect_step_data 0x1000018e8 1 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x1000018e8 1 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at18ea (h : StartupCursor origin s 0x18ea) :
    ∃ t, StartupCursor origin t 0x18ec ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18ec
    (xor_r32_r32_effect_step 0x1000018ea 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000018ea 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at18ec (h : StartupCursor origin s 0x18ec) :
    ∃ t, StartupCursor origin t 0x18ef ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 1 == 0x1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18ef
    (cmp_r8_imm8_effect_step 0x1000018ec 0xf9 0x1 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x1000018ec 0xf9 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at18ef (h : StartupCursor origin s 0x18ef) :
    ∃ t, StartupCursor origin t 0x18f2 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18f2
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000018ef 4 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000018ef 4 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at18f2 (h : StartupCursor origin s 0x18f2) :
    ∃ t, StartupCursor origin t 0x18f7 ∧
      gpr t = setReg (gpr s) 1 (0x1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18f7
    (mov_r32_imm32_effect_step 0x1000018f2 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000018f2 0xb9 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at18f7 (h : StartupCursor origin s 0x18f7) :
    ∃ t, StartupCursor origin t 0x18f9 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18f9
    (xor_r32_r32_effect_step 0x1000018f7 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000018f7 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at18f9 [DataModel σ] (h : StartupCursor origin s 0x18f9)
    (read : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, StartupCursor origin t 0x18fd ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8 == 0x0) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x18fd
    (cmp_m8_imm8_effect_step_data 0x1000018f9 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000018f9 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8) (0x0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at18fd (h : StartupCursor origin s 0x18fd) :
    ∃ t, StartupCursor origin t 0x1900 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 5 then dword s 7 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1900
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x1000018fd 5 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x1000018fd 5 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at1900 (h : StartupCursor origin s 0x1900) :
    ∃ t, StartupCursor origin t 0x1903 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1903
    (inc_r64_effect_step 0x100001900 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001900 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1903 (h : StartupCursor origin s 0x1903) :
    ∃ t, StartupCursor origin t 0x190a ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == 0x420) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x190a
    (cmp_r64_imm32_effect_step 0x100001903 0x48 0xf9 0x420 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100001903 0x48 0xf9 0x420 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (0x420) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at190a [DataModel σ] (h : StartupCursor origin s 0x190a) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x18f9 else 0x190c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x18f9 else 0x190c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000190a)
      (jcc_rel8_effect_step 0x10000190a 5 0xed) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000190a)
      (jcc_rel8_effect_exact 0x10000190a 5 0xed) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x18f9 else pcAt 0x190c) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at190c (h : StartupCursor origin s 0x190c) :
    ∃ t, StartupCursor origin t 0x190e ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x190e
    (xor_r32_r32_effect_step 0x10000190c 0xff (by decide))
    (xor_r32_r32_effect_exact 0x10000190c 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at190e (h : StartupCursor origin s 0x190e) :
    ∃ t, StartupCursor origin t 0x1910 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1910
    (xor_r32_r32_effect_step 0x10000190e 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000190e 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1910 [DataModel σ] (h : StartupCursor origin s 0x1910)
    (read : DataReadable s (gpr s 6 + (gpr s 7 <<< 0) + 0x420) 1) :
    ∃ t, StartupCursor origin t 0x1918 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (memLoad s.external (gpr s 6 + (gpr s 7 <<< 0) + 0x420) 8) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1918
    (mov_r8_m8_rex_effect_step_data 0x100001910 0x44 (by decide) 0 (.sib 6 (some 7) 0 (.d32 0x420)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100001910 0x44 (by decide) 0 (.sib 6 (some 7) 0 (.d32 0x420)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at1918 [DataModel σ] (h : Binary.Site consumeCode s 0x1918)
    (write : DataWritable s (gpr s 2 + (gpr s 7 <<< 0) + 0) 1) :
    ∃ t, CheckedByte s t 0x191c (gpr s 2 + (gpr s 7 <<< 0) + 0) (octet s 8) := by
  refine checkedWrite h 0x191c write (octet s 8)
    (mov_m8_r8_rex_effect_step_data 0x100001918 0x44 (by decide) 0 (.sib 2 (some 7) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100001918 0x44 (by decide) 0 (.sib 2 (some 7) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,write⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem at191c (h : StartupCursor origin s 0x191c) :
    ∃ t, StartupCursor origin t 0x191f ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (octet s 1 ||| octet s 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x191f
    (or_r8_r8_rex_effect_step 0x10000191c 0x44 0xc1 (by decide) (by decide))
    (or_r8_r8_rex_effect_exact 0x10000191c 0x44 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at191f (h : StartupCursor origin s 0x191f) :
    ∃ t, StartupCursor origin t 0x1922 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1922
    (inc_r64_effect_step 0x10000191f 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000191f 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at1922 (h : StartupCursor origin s 0x1922) :
    ∃ t, StartupCursor origin t 0x1926 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 7 == 0x6) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1926
    (cmp_r64_imm8_effect_step 0x100001922 0x48 0xff 0x6 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001922 0x48 0xff 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (0x6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1926 [DataModel σ] (h : StartupCursor origin s 0x1926) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x1910 else 0x1928) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x1910 else 0x1928)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001926)
      (jcc_rel8_effect_step 0x100001926 5 0xe8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001926)
      (jcc_rel8_effect_exact 0x100001926 5 0xe8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x1910 else pcAt 0x1928) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1928 (h : StartupCursor origin s 0x1928) :
    ∃ t, StartupCursor origin t 0x192d ∧
      gpr t = setReg (gpr s) 7 (0x426) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x192d
    (mov_r32_imm32_effect_step 0x100001928 0xbf (by decide) 0x426)
    (mov_r32_imm32_effect_exact 0x100001928 0xbf (by decide) 0x426)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at192d (h : StartupCursor origin s 0x192d) :
    ∃ t, StartupCursor origin t 0x1930 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1930
    (xor_r32_r32_rex_effect_step 0x10000192d 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000192d 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at1930 [DataModel σ] (h : StartupCursor origin s 0x1930)
    (read : DataReadable s (gpr s 6 + (gpr s 7 <<< 0) + 0) 1) :
    ∃ t, StartupCursor origin t 0x1934 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 6 + (gpr s 7 <<< 0) + 0) 8 == 0x0) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1934
    (cmp_m8_imm8_effect_step_data 0x100001930 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100001930 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 7 <<< 0) + 0) 8) (0x0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1934 (h : StartupCursor origin s 0x1934) :
    ∃ t, StartupCursor origin t 0x1938 ∧
      gpr t = setReg (gpr s) 0 ((if cond s 5 then dword s 8 else dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1938
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001934 5 0x41 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100001934 5 0x41 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at1938 (h : StartupCursor origin s 0x1938) :
    ∃ t, StartupCursor origin t 0x193b ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x193b
    (inc_r64_effect_step 0x100001938 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001938 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at193b (h : StartupCursor origin s 0x193b) :
    ∃ t, StartupCursor origin t 0x1942 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 7 == 0x1000) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1942
    (cmp_r64_imm32_effect_step 0x10000193b 0x48 0xff 0x1000 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x10000193b 0x48 0xff 0x1000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (0x1000) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1942 [DataModel σ] (h : StartupCursor origin s 0x1942) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x1930 else 0x1944) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x1930 else 0x1944)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001942)
      (jcc_rel8_effect_step 0x100001942 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001942)
      (jcc_rel8_effect_exact 0x100001942 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x1930 else pcAt 0x1944) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1944 (h : StartupCursor origin s 0x1944) :
    ∃ t, StartupCursor origin t 0x1946 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1946
    (xor_r32_r32_effect_step 0x100001944 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100001944 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at1946 [DataModel σ] (h : Binary.Site consumeCode s 0x1946)
    (write : DataWritable s (gpr s 6 + (gpr s 7 <<< 0) + 0) 1) :
    ∃ t, CheckedByte s t 0x194a (gpr s 6 + (gpr s 7 <<< 0) + 0) (0x0) := by
  refine checkedWrite h 0x194a write (0x0)
    (mov_m8_imm8_effect_step_data 0x100001946 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100001946 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,write⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

theorem at194a (h : StartupCursor origin s 0x194a) :
    ∃ t, StartupCursor origin t 0x194d ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x194d
    (inc_r64_effect_step 0x10000194a 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000194a 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at194d (h : StartupCursor origin s 0x194d) :
    ∃ t, StartupCursor origin t 0x1954 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 7 == 0x1000) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1954
    (cmp_r64_imm32_effect_step 0x10000194d 0x48 0xff 0x1000 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x10000194d 0x48 0xff 0x1000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (0x1000) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1954 [DataModel σ] (h : StartupCursor origin s 0x1954) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x1946 else 0x1956) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x1946 else 0x1956)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001954)
      (jcc_rel8_effect_step 0x100001954 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001954)
      (jcc_rel8_effect_exact 0x100001954 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x1946 else pcAt 0x1956) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1956 (h : StartupCursor origin s 0x1956) :
    ∃ t, StartupCursor origin t 0x1958 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1958
    (test_r32_r32_effect_step 0x100001956 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001956 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at1958 [DataModel σ] (h : StartupCursor origin s 0x1958) :
    ∃ t, StartupCursor origin t (if cond s 4 then 0x1a08 else 0x195e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 4 then 0x1a08 else 0x195e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001958)
      (jcc_rel32_effect_step 0x100001958 4 0xaa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001958)
      (jcc_rel32_effect_exact 0x100001958 4 0xaa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 4 then pcAt 0x1a08 else pcAt 0x195e) = _
      cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at195e (h : StartupCursor origin s 0x195e) :
    ∃ t, StartupCursor origin t 0x1960 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1960
    (test_r8_r8_effect_step 0x10000195e 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000195e 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at1960 [DataModel σ] (h : StartupCursor origin s 0x1960) :
    ∃ t, StartupCursor origin t (if cond s 4 then 0x1a08 else 0x1966) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 4 then 0x1a08 else 0x1966)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001960)
      (jcc_rel32_effect_step 0x100001960 4 0xa2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001960)
      (jcc_rel32_effect_exact 0x100001960 4 0xa2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 4 then pcAt 0x1a08 else pcAt 0x1966) = _
      cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1966 [DataModel σ] (h : StartupCursor origin s 0x1966)
    (read : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, StartupCursor origin t 0x1969 ∧
      gpr t = gpr s ∧
      cond t 5 = !((memLoad s.external (gpr s 2 + 0) 8 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1969
    (test_m8_imm8_effect_step_data 0x100001966 (.base 2 .none) (by decide) (by decide) (by decide) 0x1)
    (test_m8_imm8_effect_exact_data 0x100001966 (.base 2 .none) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((memLoad s.external (gpr s 2 + 0) 8 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z]

theorem at1969 [DataModel σ] (h : StartupCursor origin s 0x1969) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x1a08 else 0x196f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x1a08 else 0x196f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001969)
      (jcc_rel32_effect_step 0x100001969 5 0x99) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001969)
      (jcc_rel32_effect_exact 0x100001969 5 0x99) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x1a08 else pcAt 0x196f) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at196f (h : StartupCursor origin s 0x196f) :
    ∃ t, StartupCursor origin t 0x1973 ∧
      gpr t = setReg (gpr s) 7 (gpr s 2 + 0xc) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1973
    (lea_r64_effect_step 0x10000196f 0x48 (by decide) 7 (.base 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000196f 0x48 (by decide) 7 (.base 2 (.d8 0xc)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at1973 (h : StartupCursor origin s 0x1973) :
    ∃ t, StartupCursor origin t 0x1975 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1975
    (xor_r32_r32_effect_step 0x100001973 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001973 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at1975 [DataModel σ] (h : Binary.Site consumeCode s 0x1975)
    (write : DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, CheckedByte s t 0x1979 (gpr s 7 + (gpr s 0 <<< 0) + 0) (0x0) := by
  refine checkedWrite h 0x1979 write (0x0)
    (mov_m8_imm8_effect_step_data 0x100001975 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100001975 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,write⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

theorem at1979 (h : StartupCursor origin s 0x1979) :
    ∃ t, StartupCursor origin t 0x197c ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x197c
    (inc_r64_effect_step 0x100001979 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001979 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at197c (h : StartupCursor origin s 0x197c) :
    ∃ t, StartupCursor origin t 0x1982 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == 0x400) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1982
    (cmp_rax_imm32_effect_step 0x10000197c 0x48 0x400 (by decide))
    (cmp_rax_imm32_effect_exact 0x10000197c 0x48 0x400 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x400) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1982 [DataModel σ] (h : StartupCursor origin s 0x1982) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x1975 else 0x1984) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x1975 else 0x1984)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001982)
      (jcc_rel8_effect_step 0x100001982 5 0xf1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001982)
      (jcc_rel8_effect_exact 0x100001982 5 0xf1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x1975 else pcAt 0x1984) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1985 (h : StartupCursor origin s 0x1985) :
    ∃ t, StartupCursor origin t 0x1988 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1988
    (mov_r64_r64_effect_step 0x100001985 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001985 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at1988 (h : StartupCursor origin s 0x1988) :
    ∃ t, StartupCursor origin t 0x198d ∧
      gpr t = setReg (gpr s) 0 (0x24) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x198d
    (mov_r32_imm32_effect_step 0x100001988 0xb8 (by decide) 0x24)
    (mov_r32_imm32_effect_exact 0x100001988 0xb8 (by decide) 0x24)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at198f (h : StartupCursor origin s 0x198f) :
    ∃ t, StartupCursor origin t 0x1996 ∧
      gpr t = setReg (gpr s) 1 (gpr s 0 + (-0x401#64)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1996
    (lea_r64_effect_step 0x10000198f 0x48 (by decide) 1 (.base 0 (.d32 0xfffffbff)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000198f 0x48 (by decide) 1 (.base 0 (.d32 0xfffffbff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at1996 (h : StartupCursor origin s 0x1996) :
    ∃ t, StartupCursor origin t 0x199d ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 1).toNat < 0xfffffffffffffc00) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x199d
    (cmp_r64_imm32_effect_step 0x100001996 0x48 0xf9 0xfffffc00 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100001996 0x48 0xf9 0xfffffc00 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (0xfffffffffffffc00) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at199e [DataModel σ] (h : StartupCursor origin s 0x199e) :
    ∃ t, StartupCursor origin t (if cond s 2 then 0x1a08 else 0x19a0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 2 then 0x1a08 else 0x19a0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000199e)
      (jcc_rel8_effect_step 0x10000199e 2 0x68) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000199e)
      (jcc_rel8_effect_exact 0x10000199e 2 0x68) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 2 then pcAt 0x1a08 else pcAt 0x19a0) = _
      cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19a0 (h : StartupCursor origin s 0x19a0) :
    ∃ t, StartupCursor origin t 0x19a4 ∧
      gpr t = setReg (gpr s) 1 (gpr s 0 + (-1#64)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19a4
    (lea_r64_effect_step 0x1000019a0 0x48 (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019a0 0x48 (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at19a4 (h : StartupCursor origin s 0x19a4) :
    ∃ t, StartupCursor origin t 0x19a7 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 ^^^ dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19a7
    (xor_r32_r32_rex_effect_step 0x1000019a4 0x45 0xc9 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000019a4 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem at19a7 (h : StartupCursor origin s 0x19a7) :
    ∃ t, StartupCursor origin t 0x19b1 ∧
      gpr t = setReg (gpr s) 6 (0x4000000000003) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19b1
    (mov_r64_imm64_effect_step 0x1000019a7 0x48 0xbe (by decide) (by decide) 0x4000000000003)
    (mov_r64_imm64_effect_exact 0x1000019a7 0x48 0xbe (by decide) (by decide) 0x4000000000003)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at19b1 (h : StartupCursor origin s 0x19b1) :
    ∃ t, StartupCursor origin t 0x19b3 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19b3
    (xor_r32_r32_effect_step 0x1000019b1 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000019b1 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at19b3 (h : StartupCursor origin s 0x19b3) :
    ∃ t, StartupCursor origin t 0x19b6 ∧
      gpr t = setReg (gpr s) 8 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19b6
    (mov_r64_r64_effect_step 0x1000019b3 0x4d 0xc8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000019b3 0x4d 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at19b6 [DataModel σ] (h : StartupCursor origin s 0x19b6)
    (read : DataReadable s (gpr s 2 + (gpr s 8 <<< 0) + 0xc) 1) :
    ∃ t, StartupCursor origin t 0x19bb ∧
      gpr t = setReg (gpr s) 9 (mergeGPR 8 (memLoad s.external (gpr s 2 + (gpr s 8 <<< 0) + 0xc) 8) (gpr s 9)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19bb
    (mov_r8_m8_rex_effect_step_data 0x1000019b6 0x46 (by decide) 1 (.sib 2 (some 8) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000019b6 0x46 (by decide) 1 (.sib 2 (some 8) 0 (.d8 0xc)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at19bb (h : StartupCursor origin s 0x19bb) :
    ∃ t, StartupCursor origin t 0x19bf ∧
      gpr t = setReg (gpr s) 10 (((gpr s 9 + (-0x30#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19bf
    (lea_r32_rex_effect_step 0x1000019bb 0x45 (by decide) 2 (.base 9 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x1000019bb 0x45 (by decide) 2 (.base 9 (.d8 0xd0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at19bf (h : StartupCursor origin s 0x19bf) :
    ∃ t, StartupCursor origin t 0x19c3 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 10).toNat < 0xa) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19c3
    (cmp_r8_imm8_rex_effect_step 0x1000019bf 0x41 0xfa 0xa (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000019bf 0x41 0xfa 0xa (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 10) (0xa) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at19c3 [DataModel σ] (h : StartupCursor origin s 0x19c3) :
    ∃ t, StartupCursor origin t (if cond s 2 then 0x19ea else 0x19c5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 2 then 0x19ea else 0x19c5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019c3)
      (jcc_rel8_effect_step 0x1000019c3 2 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019c3)
      (jcc_rel8_effect_exact 0x1000019c3 2 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 2 then pcAt 0x19ea else pcAt 0x19c5) = _
      cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19c5 (h : StartupCursor origin s 0x19c5) :
    ∃ t, StartupCursor origin t 0x19c8 ∧
      gpr t = setReg (gpr s) 10 ((dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19c8
    (mov_r32_r32_rex_effect_step 0x1000019c5 0x45 0xca (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000019c5 0x45 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at19c8 (h : StartupCursor origin s 0x19c8) :
    ∃ t, StartupCursor origin t 0x19cc ∧
      gpr t = setReg (gpr s) 10 (mergeGPR 8 (octet s 10 &&& 0xdf) (gpr s 10)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19cc
    (and_r8_imm8_rex_effect_step 0x1000019c8 0x41 0xe2 0xdf (by decide) (by decide) (by decide))
    (and_r8_imm8_rex_effect_exact 0x1000019c8 0x41 0xe2 0xdf (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem at19cc (h : StartupCursor origin s 0x19cc) :
    ∃ t, StartupCursor origin t 0x19d0 ∧
      gpr t = setReg (gpr s) 10 (mergeGPR 8 (octet s 10 + 0xbf) (gpr s 10)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19d0
    (add_r8_imm8_rex_effect_step 0x1000019cc 0x41 0xc2 0xbf (by decide) (by decide) (by decide))
    (add_r8_imm8_rex_effect_exact 0x1000019cc 0x41 0xc2 0xbf (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

theorem at19d0 (h : StartupCursor origin s 0x19d0) :
    ∃ t, StartupCursor origin t 0x19d4 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 10).toNat < 0x1a) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19d4
    (cmp_r8_imm8_rex_effect_step 0x1000019d0 0x41 0xfa 0x1a (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x1000019d0 0x41 0xfa 0x1a (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 10) (0x1a) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem at19d4 [DataModel σ] (h : StartupCursor origin s 0x19d4) :
    ∃ t, StartupCursor origin t (if cond s 2 then 0x19ea else 0x19d6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 2 then 0x19ea else 0x19d6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019d4)
      (jcc_rel8_effect_step 0x1000019d4 2 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019d4)
      (jcc_rel8_effect_exact 0x1000019d4 2 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 2 then pcAt 0x19ea else pcAt 0x19d6) = _
      cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19d6 (h : StartupCursor origin s 0x19d6) :
    ∃ t, StartupCursor origin t 0x19da ∧
      gpr t = setReg (gpr s) 9 (((octet s 9).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19da
    (movzx_r32_r8_rex_effect_step 0x1000019d6 0x45 (by decide) 0xc9 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x1000019d6 0x45 (by decide) 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at19da (h : StartupCursor origin s 0x19da) :
    ∃ t, StartupCursor origin t 0x19de ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + 0xffffffd3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19de
    (add_r32_imm8_rex_effect_step 0x1000019da 0x41 0xc1 0xd3 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x1000019da 0x41 0xc1 0xd3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

theorem at19de (h : StartupCursor origin s 0x19de) :
    ∃ t, StartupCursor origin t 0x19e2 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 9).toNat ≤ 0x32) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19e2
    (cmp_r32_imm8_rex_effect_step 0x1000019de 0x41 0xf9 0x32 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x1000019de 0x41 0xf9 0x32 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) (0x32) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem at19e2 [DataModel σ] (h : StartupCursor origin s 0x19e2) :
    ∃ t, StartupCursor origin t (if cond s 7 then 0x19f4 else 0x19e4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 7 then 0x19f4 else 0x19e4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019e2)
      (jcc_rel8_effect_step 0x1000019e2 7 0x10) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019e2)
      (jcc_rel8_effect_exact 0x1000019e2 7 0x10) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 7 then pcAt 0x19f4 else pcAt 0x19e4) = _
      cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19e4 (h : StartupCursor origin s 0x19e4) :
    ∃ t, StartupCursor origin t 0x19e8 ∧
      gpr t = gpr s ∧
      cond t 3 = !(gpr s 6).getLsbD (bitOffset (gpr s 9)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19e8
    (bt_r64_r64_effect_step 0x1000019e4 0x4c (by decide) 0xce (by decide))
    (bt_r64_r64_effect_exact 0x1000019e4 0x4c (by decide) 0xce (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · rw [CoreTransfer.cond,condHolds_3]
    exact congrArg Bool.not e.flags.1

theorem at19e8 [DataModel σ] (h : StartupCursor origin s 0x19e8) :
    ∃ t, StartupCursor origin t (if cond s 3 then 0x19f4 else 0x19ea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 3 then 0x19f4 else 0x19ea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019e8)
      (jcc_rel8_effect_step 0x1000019e8 3 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019e8)
      (jcc_rel8_effect_exact 0x1000019e8 3 0xa) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 3 then pcAt 0x19f4 else pcAt 0x19ea) = _
      cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19ea (h : StartupCursor origin s 0x19ea) :
    ∃ t, StartupCursor origin t 0x19ed ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19ed
    (inc_r64_effect_step 0x1000019ea 0x49 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000019ea 0x49 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at19ed (h : StartupCursor origin s 0x19ed) :
    ∃ t, StartupCursor origin t 0x19f0 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == gpr s 8) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19f0
    (cmp_r64_r64_effect_step 0x1000019ed 0x4c 0xc0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000019ed 0x4c 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at19f0 [DataModel σ] (h : StartupCursor origin s 0x19f0) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x19b6 else 0x19f2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x19b6 else 0x19f2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019f0)
      (jcc_rel8_effect_step 0x1000019f0 5 0xc4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019f0)
      (jcc_rel8_effect_exact 0x1000019f0 5 0xc4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x19b6 else pcAt 0x19f2) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19f2 [DataModel σ] [StackModel σ] (h : StartupCursor origin s 0x19f2) :
    ∃ t, StartupCursor origin t 0x1a02 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a02
    (jmp_rel8_effect_step_data 0x1000019f2 0xe (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000019f2 0xe (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at19f4 (h : StartupCursor origin s 0x19f4) :
    ∃ t, StartupCursor origin t 0x19f8 ∧
      gpr t = setReg (gpr s) 9 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19f8
    (lea_r64_effect_step 0x1000019f4 0x4d (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019f4 0x4d (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at19f8 (h : StartupCursor origin s 0x19f8) :
    ∃ t, StartupCursor origin t 0x19fb ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 1 (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19fb
    (mov_r8_imm8_rex_effect_step 0x1000019f8 0x40 (by decide) 0xb7 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x1000019f8 0x40 (by decide) 0xb7 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at19fb (h : StartupCursor origin s 0x19fb) :
    ∃ t, StartupCursor origin t 0x19fe ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == gpr s 8) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x19fe
    (cmp_r64_r64_effect_step 0x1000019fb 0x4c 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000019fb 0x4c 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at19fe [DataModel σ] (h : StartupCursor origin s 0x19fe) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x19b3 else 0x1a00) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x19b3 else 0x1a00)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019fe)
      (jcc_rel8_effect_step 0x1000019fe 5 0xb3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019fe)
      (jcc_rel8_effect_exact 0x1000019fe 5 0xb3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x19b3 else pcAt 0x1a00) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1a00 [DataModel σ] [StackModel σ] (h : StartupCursor origin s 0x1a00) :
    ∃ t, StartupCursor origin t 0x1a08 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a08
    (jmp_rel8_effect_step_data 0x100001a00 0x6 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100001a00 0x6 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1a02 (h : StartupCursor origin s 0x1a02) :
    ∃ t, StartupCursor origin t 0x1a06 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 7 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a06
    (test_r8_imm8_effect_step 0x100001a02 0x40 0xc7 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_effect_exact 0x100001a02 0x40 0xc7 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 7 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

theorem at1a06 [DataModel σ] (h : StartupCursor origin s 0x1a06) :
    ∃ t, StartupCursor origin t (if cond s 4 then 0x1a1d else 0x1a08) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 4 then 0x1a1d else 0x1a08)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a06)
      (jcc_rel8_effect_step 0x100001a06 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a06)
      (jcc_rel8_effect_exact 0x100001a06 4 0x15) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 4 then pcAt 0x1a1d else pcAt 0x1a08) = _
      cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1a08 (h : StartupCursor origin s 0x1a08) :
    ∃ t, StartupCursor origin t 0x1a0a ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a0a
    (xor_r32_r32_effect_step 0x100001a08 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100001a08 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at1a0a (h : StartupCursor origin s 0x1a0a) :
    ∃ t, StartupCursor origin t 0x1a0c ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a0c
    (xor_r32_r32_effect_step 0x100001a0a 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100001a0a 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1a0c [DataModel σ] (h : Binary.Site consumeCode s 0x1a0c)
    (write : DataWritable s (gpr s 2 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, CheckedByte s t 0x1a10 (gpr s 2 + (gpr s 1 <<< 0) + 0) (0x0) := by
  refine checkedWrite h 0x1a10 write (0x0)
    (mov_m8_imm8_effect_step_data 0x100001a0c (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100001a0c (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,write⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

theorem at1a10 (h : StartupCursor origin s 0x1a10) :
    ∃ t, StartupCursor origin t 0x1a13 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a13
    (inc_r64_effect_step 0x100001a10 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001a10 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1a13 (h : StartupCursor origin s 0x1a13) :
    ∃ t, StartupCursor origin t 0x1a1a ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == 0x40c) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a1a
    (cmp_r64_imm32_effect_step 0x100001a13 0x48 0xf9 0x40c (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100001a13 0x48 0xf9 0x40c (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (0x40c) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1a1a [DataModel σ] (h : StartupCursor origin s 0x1a1a) :
    ∃ t, StartupCursor origin t (if cond s 5 then 0x1a0c else 0x1a1c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := advanceCursor h (if cond s 5 then 0x1a0c else 0x1a1c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001a1a)
      (jcc_rel8_effect_step 0x100001a1a 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001a1a)
      (jcc_rel8_effect_exact 0x100001a1a 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 5 then pcAt 0x1a0c else pcAt 0x1a1c) = _
      cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1a20 (h : StartupCursor origin s 0x1a20) :
    ∃ t, StartupCursor origin t 0x1a25 ∧
      gpr t = setReg (gpr s) 0 (0x1) := by
  obtain ⟨t,go,e⟩ := advanceCursor h 0x1a25
    (mov_r32_imm32_effect_step 0x100001a20 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001a20 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
