import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple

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

theorem at6c0 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6c0)
    (read : DataReadable s (gpr s 9 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6c5 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 9 + (gpr s 2 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6c5
    (movzx_r32_m8_rex_effect_step_data 0x1000006c0 0x45 (by decide) 0 (.sib 9 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000006c0 0x45 (by decide) 0 (.sib 9 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem at6c5 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6c5)
    (read : DataReadable s (gpr s 10 + (gpr s 2 <<< 0) + 0) 1) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6c9 ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 8) == (memLoad s.external (gpr s 10 + (gpr s 2 <<< 0) + 0) 8)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6c9
    (cmp_r8_m8_rex_effect_step_data 0x1000006c5 0x45 (by decide) 0 (.sib 10 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (cmp_r8_m8_rex_effect_exact_data 0x1000006c5 0x45 (by decide) 0 (.sib 10 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 8) (memLoad s.external (gpr s 10 + (gpr s 2 <<< 0) + 0) 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at6c9 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6c9) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x684 else 0x6cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x684 else 0x6cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006c9) (jcc_rel8_effect_step 0x1000006c9 5 0xb9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006c9) (jcc_rel8_effect_exact 0x1000006c9 5 0xb9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x684 else pcAt 0x6cb) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at6cb (h : Compiled.Cursor parseCode origin s 0x6cb) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6ce ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6ce
    (inc_r64_effect_step 0x1000006cb 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000006cb 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at6ce (h : Compiled.Cursor parseCode origin s 0x6ce) :
    ∃ t, Compiled.Cursor parseCode origin t 0x6d1 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 6) == (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x6d1
    (cmp_r64_r64_effect_step 0x1000006ce 0x48 0xd6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000006ce 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 6) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at6d1 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x6d1) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x6c0 else 0x6d3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x6c0 else 0x6d3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000006d1) (jcc_rel8_effect_step 0x1000006d1 5 0xed) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000006d1) (jcc_rel8_effect_exact 0x1000006d1 5 0xed) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x6c0 else pcAt 0x6d3) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
