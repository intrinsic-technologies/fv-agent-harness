import Harness.Proofs.Transfer.Code

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable [DataModel σ]
section
variable [StackModel σ]

theorem enterLoop (h : Here s 0x13) :
    ∃ t, Same s t 0x4d := by
  obtain ⟨t,go,e⟩ := one h 0x4d
    (jmp_rel8_effect_step_data 0x100000b13 0x38 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000b13 0x38 (Nat.lt_of_lt_of_le (by decide) h.wide)) rfl rfl
    rfl
  refine ⟨t,go,?_⟩
  exact fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem afterWrite (h : Here s 0x6f) :
    ∃ t, Same s t 0x24 := by
  obtain ⟨t,go,e⟩ := one h 0x24
    (jmp_rel8_effect_step_data 0x100000b6f 0xb3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000b6f 0xb3 (Nat.lt_of_lt_of_le (by decide) h.wide)) rfl rfl
    rfl
  refine ⟨t,go,?_⟩
  exact fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end

theorem branchOnError (h : Here s 0x4b) :
    ∃ t, Same s t (if cond s 4 then 0x71 else 0x4d) := by
  obtain ⟨t,go,e⟩ := one h (if cond s 4 then 0x71 else 0x4d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b4b)
      (jcc_rel8_effect_step 0x100000b4b 4 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b4b)
      (jcc_rel8_effect_exact 0x100000b4b 4 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩)) rfl rfl
    (by change (if cond s 4 then pc 0x71 else pc 0x4d) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem branchOnEmpty (h : Here s 0x50) :
    ∃ t, Same s t (if cond s 4 then 0x77 else 0x52) := by
  obtain ⟨t,go,e⟩ := one h (if cond s 4 then 0x77 else 0x52)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b50)
      (jcc_rel8_effect_step 0x100000b50 4 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b50)
      (jcc_rel8_effect_exact 0x100000b50 4 0x25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩)) rfl rfl
    (by change (if cond s 4 then pc 0x77 else pc 0x52) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem branchOnRead (h : Here s 0x66) :
    ∃ t, Same s t (if cond s 5 then 0x20 else 0x68) := by
  obtain ⟨t,go,e⟩ := one h (if cond s 5 then 0x20 else 0x68)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b66)
      (jcc_rel8_effect_step 0x100000b66 5 0xb8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b66)
      (jcc_rel8_effect_exact 0x100000b66 5 0xb8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩)) rfl rfl
    (by change (if cond s 5 then pc 0x20 else pc 0x68) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.CoreTransfer
