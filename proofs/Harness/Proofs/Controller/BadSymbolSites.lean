import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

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

theorem at786 (h : Compiled.Cursor parseCode origin s 0x786) :
    ∃ t, Compiled.Cursor parseCode origin t 0x78a ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 8 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x78a
    (test_r8_imm8_effect_step 0x100000786 0x41 0xc0 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_effect_exact 0x100000786 0x41 0xc0 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 8 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

theorem at78a [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x78a) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 4 then 0x7aa else 0x78c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x7aa else 0x78c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000078a) (jcc_rel8_effect_step 0x10000078a 4 0x1e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000078a) (jcc_rel8_effect_exact 0x10000078a 4 0x1e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x7aa else pcAt 0x78c) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at78c (h : Compiled.Cursor parseCode origin s 0x78c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x78f ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x78f
    (xor_r32_r32_rex_effect_step 0x10000078c 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000078c 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem at78f [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x78f)
    (read : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.Cursor parseCode origin t 0x793 ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x793
    (mov_r64_m64_effect_step_data 0x10000078f 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000078f 0x4c (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem at793 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x793)
    (read : DataReadable s (gpr s 5 + (-48#64)) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x797 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-48#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x797
    (mov_r32_m32_effect_step_data 0x100000793 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000793 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at797 (h : Compiled.Cursor parseCode origin s 0x797) :
    ∃ t, Compiled.Cursor parseCode origin t 0x79e ∧
      gpr t = setReg (gpr s) 10 0x100302010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x79e
    (lea_r64_effect_step 0x100000797 0x4c (by decide) 2 (.rip 0x301872) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000797 0x4c (by decide) 2 (.rip 0x301872) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at79e (h : Compiled.Cursor parseCode origin s 0x79e) :
    ∃ t, Compiled.Cursor parseCode origin t 0x7a5 ∧
      gpr t = setReg (gpr s) 11 0x100202010 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x7a5
    (lea_r64_effect_step 0x10000079e 0x4c (by decide) 3 (.rip 0x20186b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000079e 0x4c (by decide) 3 (.rip 0x20186b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at7a5 [DataModel σ] [StackModel σ] (h : Compiled.Cursor parseCode origin s 0x7a5) :
    ∃ t, Compiled.Cursor parseCode origin t 0x649 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x649
    (jmp_rel32_effect_step_data 0x1000007a5 0xfffffe9f (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000007a5 0xfffffe9f (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
