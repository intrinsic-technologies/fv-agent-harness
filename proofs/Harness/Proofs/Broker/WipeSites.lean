import Harness.Proofs.Broker.WipeCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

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

theorem at5f1 (h : Cursor wipeCode origin s 0x5f1) :
    ∃ t, Cursor wipeCode origin t 0x5f4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x5f4
    (mov_r64_r64_effect_step 0x1000005f1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000005f1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at5f4 (h : Cursor wipeCode origin s 0x5f4) :
    ∃ t, Cursor wipeCode origin t 0x5f7 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 6 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x5f7
    (test_r64_r64_effect_step 0x1000005f4 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000005f4 0x48 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((gpr s 6 &&& gpr s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at5f7 [DataModel σ] (h : Cursor wipeCode origin s 0x5f7) :
    ∃ t, Cursor wipeCode origin t (if cond s 4 then 0x60c else 0x5f9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x60c else 0x5f9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005f7) (jcc_rel8_effect_step 0x1000005f7 4 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005f7) (jcc_rel8_effect_exact 0x1000005f7 4 0x13) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x60c else pcAt 0x5f9) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at5f9 (h : Cursor wipeCode origin s 0x5f9) :
    ∃ t, Cursor wipeCode origin t 0x5fb ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x5fb
    (xor_r32_r32_effect_step 0x1000005f9 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000005f9 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at5fb (h : Cursor wipeCode origin s 0x5fb) :
    ∃ t, Cursor wipeCode origin t 0x600 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x600
    (nop_m_effect_step 0x1000005fb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000005fb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at604 (h : Cursor wipeCode origin s 0x604) :
    ∃ t, Cursor wipeCode origin t 0x607 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x607
    (inc_r64_effect_step 0x100000604 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000604 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at607 (h : Cursor wipeCode origin s 0x607) :
    ∃ t, Cursor wipeCode origin t 0x60a ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 6) == (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x60a
    (cmp_r64_r64_effect_step 0x100000607 0x48 0xc6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000607 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 6) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at60a [DataModel σ] (h : Cursor wipeCode origin s 0x60a) :
    ∃ t, Cursor wipeCode origin t (if cond s 5 then 0x600 else 0x60c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x600 else 0x60c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000060a) (jcc_rel8_effect_step 0x10000060a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000060a) (jcc_rel8_effect_exact 0x10000060a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x600 else pcAt 0x60c) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end Binary

end JobChannel.Broker.Linked
