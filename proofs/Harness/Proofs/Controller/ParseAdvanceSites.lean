import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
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

theorem at556 (h : Compiled.Cursor parseCode origin s 0x556) :
    ∃ t, Compiled.Cursor parseCode origin t 0x559 ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x559
    (inc_r64_effect_step 0x100000556 0x49 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000556 0x49 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at559 (h : Compiled.Cursor parseCode origin s 0x559) :
    ∃ t, Compiled.Cursor parseCode origin t 0x55c ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 14).toNat < (gpr s 9).toNat) ∧
      cond t 5 = !(gpr s 14 == gpr s 9) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x55c
    (cmp_r64_r64_effect_step 0x100000559 0x4d 0xce (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000559 0x4d 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 14) (gpr s 9) := sameFlags e.flags
    unfold CoreTransfer.cond
    rw [condHolds_3,condHolds_5,f,Refine.cmpSpec_CF,cmpSpec_ZF]; exact ⟨rfl,rfl⟩

theorem at55c (h : Compiled.Cursor parseCode origin s 0x55c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x560 ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 3 then 1 else 0) (gpr s 15)) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x560
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000055c 3 0x41 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x10000055c 3 0x41 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at560 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x560) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x520 else 0x562) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x520 else 0x562)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000560) (jcc_rel8_effect_step 0x100000560 5 0xbe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000560) (jcc_rel8_effect_exact 0x100000560 5 0xbe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x520 else pcAt 0x562) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at562 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x562) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7ff ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7ff
    (jmp_rel32_effect_step_data 0x100000562 0x298 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000562 0x298 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
