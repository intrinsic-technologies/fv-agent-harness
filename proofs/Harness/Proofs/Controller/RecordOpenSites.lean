import Harness.Proofs.Controller.DriveCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {origin : X86.State σ} {ed : Edition}

theorem at841 (h : Compiled.Cursor (recordCode ed) origin s 0x841) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x844 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x844
    (mov_r64_r64_effect_step 0x100000841 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000841 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at84e (h : Compiled.Cursor (recordCode ed) origin s 0x84e) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x851 ∧
      gpr t = setReg (gpr s) 15 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x851
    (mov_r64_r64_effect_step 0x10000084e 0x49 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000084e 0x49 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem at851 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x851)
    (read : DataReadable s (gpr s 7 + 8) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x854 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + 8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x854
    (mov_r32_m32_low_effect_step_data 0x100000851 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000851 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at854 (h : Compiled.Cursor (recordCode ed) origin s 0x854) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x85b ∧
      gpr t = setReg (gpr s) 14 replyAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x85b
    (lea_r64_effect_step 0x100000854 0x4c (by decide) 6 (.rip 0x2017b5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000854 0x4c (by decide) 6 (.rip 0x2017b5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem at85b (h : Compiled.Cursor (recordCode ed) origin s 0x85b) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x85e ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x85e
    (add_r64_r64_effect_step 0x10000085b 0x49 0xc6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000085b 0x49 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at85e [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x85e)
    (read : DataReadable s (gpr s 7 + 0) 4) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t 0x861 ∧
      gpr t = gpr s ∧
      cond t 5 = !((memLoad s.external (gpr s 7 + 0) 32) == 0x7) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x861
    (cmp_m32_imm8_effect_step_data 0x10000085e (.base 7 .none) (by decide) (by decide) (by decide) 0x7)
    (cmp_m32_imm8_effect_exact_data 0x10000085e (.base 7 .none) (by decide) (by decide) (by decide) 0x7)
    ⟨h.rip,read⟩ rfl rfl rfl rfl (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 32) 0x7 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at861 [DataModel σ] (h : Compiled.Cursor (recordCode ed) origin s 0x861) :
    ∃ t, Compiled.Cursor (recordCode ed) origin t (if cond s 5 then 0x8af else 0x863) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x8af else 0x863)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000861) (jcc_rel8_effect_step 0x100000861 5 0x4c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000861) (jcc_rel8_effect_exact 0x100000861 5 0x4c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x8af else pcAt 0x863) = _
        cases cond s 5 <;> rfl) (by rw [recordBase, recordLength]; decide)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
