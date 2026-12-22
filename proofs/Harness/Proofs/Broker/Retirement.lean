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

theorem run93 (h : Point root s 0x93) :
    ∃ t, Point root t 0x95 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0x95
    (xor_r32_r32_effect_step 0x10000059d 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000059d 0xc9 (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 1,.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem run95 (h : Point root s 0x95) :
    ∃ t, Point root t 0x97 ∧
      gpr t = gpr s ∧ (CoreTransfer.status t).ZF = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := single h 0x97
    (test_r32_r32_effect_step 0x10000059f 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x10000059f 0xc0 (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [z,BitVec.and_self]

theorem run97 (h : Point root s 0x97) :
    ∃ t, Point root t 0x9a ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 2)) ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := single h 0x9a
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000005a1 4 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000005a1 4 0xc2 (by decide) (by decide) c)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl

theorem run9a (h : Point root s 0x9a) :
    ∃ t, Point root t 0xa0 ∧
      gpr t = setReg (gpr s) 15 1 ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := single h 0xa0
    (mov_r32_imm32_rex_effect_step 0x1000005a4 0x41 0xbf (by decide) (by decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x1000005a4 0x41 0xbf (by decide) (by decide) 1) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 15,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 15) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl

theorem runa0 (h : Point root s 0xa0) :
    ∃ t, Point root t 0xa4 ∧
      gpr t = setReg (gpr s) 12 ((if cond s 4 then dword s 15 else dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0xa4
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000005aa 4 0x45 (by decide) 0xe7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000005aa 4 0x45 (by decide) 0xe7 (by decide) c)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 12) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem runa4 (h : Point root s 0xa4) :
    ∃ t, Point root t 0xa6 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ||| dword s 3).setWidth 64) ∧
      (CoreTransfer.status t).ZF = ((dword s 0 ||| dword s 3) == 0) := by
  obtain ⟨t,go,e⟩ := single h 0xa6
    (or_r32_r32_effect_step 0x1000005ae 0xd8 (by decide))
    (or_r32_r32_effect_exact 0x1000005ae 0xd8 (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 0,.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · exact e.flags.2.2.2.1

theorem runa6 (h : Point root s 0xa6) :
    ∃ t, Point root t (if cond s 4 then 0xcc else 0xa8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := single h (if cond s 4 then 0xcc else 0xa8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005b0)
      (jcc_rel8_effect_step 0x1000005b0 4 0x24) (fun _ ip => ⟨ip,fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005b0)
      (jcc_rel8_effect_exact 0x1000005b0 4 0x24) (fun _ ip => ⟨ip,fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩)) rfl rfl
    (by change (if cond s 4 then pc 0xcc else pc 0xa8) = _
        cases cond s 4 <;> rfl)
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem runa8 (h : Point root s 0xa8) :
    ∃ t, Point root t 0xaa ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (octet s 2) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := single h 0xaa
    (mov_r8_r8_effect_step 0x1000005b2 0xd1 (by decide) (by decide) (by decide))
    (mov_r8_r8_effect_exact 0x1000005b2 0xd1 (by decide) (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 1,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem runaa [StackModel σ] (h : Point root s 0xaa) :
    ∃ t, Point root t 0xb8 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := single h 0xb8
    (jmp_rel8_effect_step_data 0x1000005b4 0x0c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000005b4 0x0c (Nat.lt_of_lt_of_le (by decide) h.wide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem runac (h : Point root s 0xac) :
    ∃ t, Point root t 0xaf ∧
      gpr t = gpr s ∧ (CoreTransfer.status t).ZF = (octet s 13 == 0) := by
  obtain ⟨t,go,e⟩ := single h 0xaf
    (test_r8_r8_rex_effect_step 0x1000005b6 0x45 0xed (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x1000005b6 0x45 0xed (by decide) (by decide)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.flags,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 13 &&& octet s 13) == 0) := e.flags.2.2.2.1
    rw [z,BitVec.and_self]

theorem runaf (h : Point root s 0xaf) :
    ∃ t, Point root t 0xb4 ∧
      gpr t = setReg (gpr s) 1 1 ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := single h 0xb4
    (mov_r32_imm32_effect_step 0x1000005b9 0xb9 (by decide) 1)
    (mov_r32_imm32_effect_exact 0x1000005b9 0xb9 (by decide) 1) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 1,.rip]; decide) rfl)
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl

theorem runb4 (h : Point root s 0xb4) :
    ∃ t, Point root t 0xb8 ∧
      gpr t = setReg (gpr s) 12 ((if cond s 5 then dword s 1 else dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0xb8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000005be 5 0x44 (by decide) 0xe1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000005be 5 0x44 (by decide) 0xe1 (by decide) c)) rfl rfl rfl
    (fun _ ef => ef.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 12,.rip]; decide) rfl)
  refine ⟨t,go,?_⟩
  · refine written (t := t) (s := s) (d := 12) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

end JobChannel.Broker.Linked
