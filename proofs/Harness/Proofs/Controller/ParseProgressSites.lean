import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple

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

theorem at73f (h : Compiled.Cursor parseCode origin s 0x73f) :
    ∃ t, Compiled.Cursor parseCode origin t 0x742 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 13).toNat < (gpr s 6).toNat) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x742
    (cmp_r64_r64_effect_step 0x10000073f 0x49 0xf5 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000073f 0x49 0xf5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 13) (gpr s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at742 (h : Compiled.Cursor parseCode origin s 0x742) :
    ∃ t, Compiled.Cursor parseCode origin t 0x746 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x746
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000742 2 0x41 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000742 2 0x41 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at746 (h : Compiled.Cursor parseCode origin s 0x746) :
    ∃ t, Compiled.Cursor parseCode origin t 0x74a ∧
      gpr t = setReg (gpr s) 2 (gpr s 10 + (gpr s 13 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x74a
    (lea_r64_effect_step 0x100000746 0x4b (by decide) 2 (.sib 10 (some 13) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000746 0x4b (by decide) 2 (.sib 10 (some 13) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at74a (h : Compiled.Cursor parseCode origin s 0x74a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x74d ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x74d
    (inc_r64_effect_step 0x10000074a 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000074a 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at74d (h : Compiled.Cursor parseCode origin s 0x74d) :
    ∃ t, Compiled.Cursor parseCode origin t 0x750 ∧
      gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x750
    (inc_r64_effect_step 0x10000074d 0x49 0xc5 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000074d 0x49 0xc5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at750 (h : Compiled.Cursor parseCode origin s 0x750) :
    ∃ t, Compiled.Cursor parseCode origin t 0x754 ∧
      gpr t = gpr s ∧
      cond t 4 = ((gpr s 2) == 0x1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x754
    (cmp_r64_imm8_effect_step 0x100000750 0x48 0xfa 0x1 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000750 0x48 0xfa 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) 0x1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at754 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x754) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x7aa else 0x756) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x7aa else 0x756)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000754) (jcc_rel8_effect_step 0x100000754 4 0x54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000754) (jcc_rel8_effect_exact 0x100000754 4 0x54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x7aa else pcAt 0x756) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
