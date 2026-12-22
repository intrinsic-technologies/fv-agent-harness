import Harness.Proofs.Broker.Point
import Harness.Proofs.Transfer.Moves
import Harness.Proofs.Transfer.Compare
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.R8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple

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
variable [DataModel σ] {root : X86.State σ}

theorem runb8 (h : Point root s 0xb8) :
    ∃ t, Point root t 0xbb ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0xbb
    (inc_r32_rex_effect_step 0x1000005c2 0x41 0xc6 (by decide) (by decide) (by decide))
    (inc_r32_rex_effect_exact 0x1000005c2 0x41 0xc6 (by decide) (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 14,.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 14) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem runbb (h : Point root s 0xbb) :
    ∃ t, Point root t 0xbe ∧
      gpr t = setReg (gpr s) 15 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0xbe
    (mov_r32_r32_rex_effect_step 0x1000005c5 0x45 0xe7 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000005c5 0x45 0xe7 (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem runbe (h : Point root s 0xbe) :
    ∃ t, Point root t 0xc1 ∧
      gpr t = gpr s ∧ (CoreTransfer.status t).ZF = (dword s 5 == dword s 14) := by
  obtain ⟨t,go,e⟩ := single h 0xc1
    (cmp_r32_r32_rex_effect_step 0x1000005c8 0x44 0xf5 (by decide) (by decide))
    (cmp_r32_r32_rex_effect_exact 0x1000005c8 0x44 0xf5 (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 5) (dword s 14) := sameFlags e.flags
    rw [f,cmpSpec_ZF]

theorem runc1 (h : Point root s 0xc1) :
    ∃ t, Point root t (if cond s 5 then 0x1f else 0xc7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := single h (if cond s 5 then 0x1f else 0xc7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005cb)
      (jcc_rel32_effect_step 0x1000005cb 5 0xffffff58) (fun _ ip => ⟨ip,fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005cb)
      (jcc_rel32_effect_exact 0x1000005cb 5 0xffffff58) (fun _ ip => ⟨ip,fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩)) rfl rfl
    (by change (if cond s 5 then pc 0x1f else pc 0xc7) = _
        cases cond s 5 <;> rfl)
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem runc7 [StackModel σ] (h : Point root s 0xc7) :
    ∃ t, Point root t 0xcc ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := single h 0xcc
    (jmp_rel8_effect_step_data 0x1000005d1 0x03 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000005d1 0x03 (Nat.lt_of_lt_of_le (by decide) h.wide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem runc9 (h : Point root s 0xc9) :
    ∃ t, Point root t 0xcc ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0xcc
    (xor_r32_r32_rex_effect_step 0x1000005d3 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x1000005d3 0x45 0xff (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 15,.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem runcc (h : Point root s 0xcc) :
    ∃ t, Point root t 0xcf ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0xcf
    (mov_r32_r32_rex_effect_step 0x1000005d6 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000005d6 0x44 0xf8 (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.Broker.Linked
