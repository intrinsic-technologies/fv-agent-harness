import Harness.Proofs.Controller.FirstCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Shr.Generated.Cl.Triple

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

theorem atd0 (h : Compiled.Cursor sendCode origin s 0xd0) :
    ∃ t, Compiled.Cursor sendCode origin t 0xd3 ∧
      gpr t = setReg (gpr s) 2 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xd3
    (mov_r32_r32_rex_effect_step 0x1000000d0 0x44 0xf2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000000d0 0x44 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem atd3 (h : Compiled.Cursor sendCode origin s 0xd3) :
    ∃ t, Compiled.Cursor sendCode origin t 0xd5 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 >>> shiftCount 32 (octet s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xd5
    (shr_r32_cl_effect_step 0x1000000d3 0xea (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x1000000d3 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem atd7 (h : Compiled.Cursor sendCode origin s 0xd7) :
    ∃ t, Compiled.Cursor sendCode origin t 0xdb ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 8) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xdb
    (add_r64_imm8_effect_step 0x1000000d7 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000000d7 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem atdb (h : Compiled.Cursor sendCode origin s 0xdb) :
    ∃ t, Compiled.Cursor sendCode origin t 0xde ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xde
    (inc_r64_effect_step 0x1000000db 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000db 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem atde (h : Compiled.Cursor sendCode origin s 0xde) :
    ∃ t, Compiled.Cursor sendCode origin t 0xe2 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 1) == 0x20) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0xe2
    (cmp_r64_imm8_effect_step 0x1000000de 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000000de 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) 0x20 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem ate2 [DataModel σ] (h : Compiled.Cursor sendCode origin s 0xe2) :
    ∃ t, Compiled.Cursor sendCode origin t (if cond s 5 then 0xd0 else 0xe4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0xd0 else 0xe4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000e2) (jcc_rel8_effect_step 0x1000000e2 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000e2) (jcc_rel8_effect_exact 0x1000000e2 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0xd0 else pcAt 0xe4) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
