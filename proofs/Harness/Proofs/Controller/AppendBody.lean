import Harness.Proofs.Controller.Image
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Nop.Triple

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

variable {origin : X86.State σ}

theorem at48e (h : Compiled.Cursor appendCode origin s 0x48e) :
    ∃ t, Compiled.Cursor appendCode origin t 0x490 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x490
    (nop_66_effect_step 0x10000048e)
    (nop_66_effect_exact 0x10000048e)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at490 [DataModel σ] (h : Compiled.Cursor appendCode origin s 0x490)
    (read : DataReadable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor appendCode origin t 0x495 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x495
    (movzx_r32_m8_rex_effect_step_data 0x100000490 0x44 (by decide) 1 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000490 0x44 (by decide) 1 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at495 (h : Compiled.Cursor appendCode origin s 0x495) :
    ∃ t, Compiled.Cursor appendCode origin t 0x499 ∧
      gpr t = setReg (gpr s) 10 (((gpr s 1 + (gpr s 0 <<< 0) + 0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x499
    (lea_r32_rex_effect_step 0x100000495 0x44 (by decide) 2 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000495 0x44 (by decide) 2 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at49d (h : Compiled.Cursor appendCode origin s 0x49d) :
    ∃ t, Compiled.Cursor appendCode origin t 0x4a0 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4a0
    (inc_r64_effect_step 0x10000049d 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000049d 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at4a0 (h : Compiled.Cursor appendCode origin s 0x4a0) :
    ∃ t, Compiled.Cursor appendCode origin t 0x4a3 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 2) == (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4a3
    (cmp_r64_r64_effect_step 0x1000004a0 0x48 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000004a0 0x48 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at4a3 [DataModel σ] (h : Compiled.Cursor appendCode origin s 0x4a3) :
    ∃ t, Compiled.Cursor appendCode origin t (if cond s 5 then 0x490 else 0x4a5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x490 else 0x4a5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000004a3) (jcc_rel8_effect_step 0x1000004a3 5 0xeb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000004a3) (jcc_rel8_effect_exact 0x1000004a3 5 0xeb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x490 else pcAt 0x4a5) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at4a5 (h : Compiled.Cursor appendCode origin s 0x4a5) :
    ∃ t, Compiled.Cursor appendCode origin t 0x4a7 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4a7
    (add_r32_r32_effect_step 0x1000004a5 0xf1 (by decide))
    (add_r32_r32_effect_exact 0x1000004a5 0xf1 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at4ad (h : Compiled.Cursor appendCode origin s 0x4ad) :
    ∃ t, Compiled.Cursor appendCode origin t 0x4b2 ∧
      gpr t = setReg (gpr s) 0 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x4b2
    (mov_r32_imm32_effect_step 0x1000004ad 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000004ad 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.Controller
