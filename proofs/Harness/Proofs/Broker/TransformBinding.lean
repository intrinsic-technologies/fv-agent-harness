import Harness.Proofs.Broker.CryptoCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable {origin : X86.State σ}

theorem at297 [DataModel σ] (h : Cursor transformCode origin s 0x297)
    (read : DataReadable s (gpr s 0 + (gpr s 1 <<< 0) + 32) 1) :
    ∃ t, Cursor transformCode origin t 0x29b ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (memLoad s.external (gpr s 0 + (gpr s 1 <<< 0) + 32) 8) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := exec h 0x29b
    (mov_r8_m8_effect_step_data 0x100000297 2 (by decide) (.sib 0 (some 1) 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x100000297 2 (by decide) (.sib 0 (some 1) 0 (.d8 0x20)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at29f (h : Cursor transformCode origin s 0x29f) :
    ∃ t, Cursor transformCode origin t 0x2a2 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x2a2
    (inc_r64_effect_step 0x10000029f 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000029f 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at2a2 (h : Cursor transformCode origin s 0x2a2) :
    ∃ t, Cursor transformCode origin t 0x2a6 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 0) == 0x20) := by
  obtain ⟨t,go,e⟩ := exec h 0x2a6
    (cmp_r64_imm8_effect_step 0x1000002a2 0x48 0xf8 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000002a2 0x48 0xf8 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 0x20 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at2a6 [DataModel σ] (h : Cursor transformCode origin s 0x2a6) :
    ∃ t, Cursor transformCode origin t (if cond s 5 then 0x297 else 0x2a8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x297 else 0x2a8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000002a6) (jcc_rel8_effect_step 0x1000002a6 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000002a6) (jcc_rel8_effect_exact 0x1000002a6 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x297 else pcAt 0x2a8) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at2a8 (h : Cursor transformCode origin s 0x2a8) :
    ∃ t, Cursor transformCode origin t 0x2af ∧
      gpr t = setReg (gpr s) 6 0x100003000 := by
  obtain ⟨t,go,e⟩ := exec h 0x2af
    (lea_r64_effect_step 0x1000002a8 0x48 (by decide) 6 (.rip 0x2d51) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000002a8 0x48 (by decide) 6 (.rip 0x2d51) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at2af (h : Cursor transformCode origin s 0x2af) :
    ∃ t, Cursor transformCode origin t 0x2b4 ∧
      gpr t = setReg (gpr s) 7 (gpr s 4 + 80) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b4
    (lea_r64_effect_step 0x1000002af 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x50)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000002af 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x50)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at2b4 (h : Cursor transformCode origin s 0x2b4) :
    ∃ t, Cursor transformCode origin t 0x2b9 ∧
      gpr t = setReg (gpr s) 2 (gpr s 4 + 16) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b9
    (lea_r64_effect_step 0x1000002b4 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000002b4 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

end Binary

end JobChannel.Broker.Linked
