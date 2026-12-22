import Harness.Proofs.Controller.ReplyCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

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

theorem at146 (h : Compiled.Cursor inputMain origin s 0x146) :
    ∃ t, Compiled.Cursor inputMain origin t 0x148 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x148
    (test_r32_r32_effect_step 0x100000146 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000146 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at148 (h : Compiled.Cursor inputMain origin s 0x148) :
    ∃ t, Compiled.Cursor inputMain origin t 0x14f ∧
      gpr t = setReg (gpr s) 14 0x100302010 ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x14f
    (lea_r64_effect_step 0x100000148 0x4c (by decide) 6 (.rip 0x301ec1) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000148 0x4c (by decide) 6 (.rip 0x301ec1) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 14) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at14f [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x14f) :
    ∃ t, Compiled.Cursor inputMain origin t (if cond s 4 then 0x157 else 0x151) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x157 else 0x151)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000014f) (jcc_rel8_effect_step 0x10000014f 4 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000014f) (jcc_rel8_effect_exact 0x10000014f 4 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x157 else pcAt 0x151) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at151 [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x151)
    (read : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.Cursor inputMain origin t 0x155 ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x155
    (mov_r64_m64_effect_step_data 0x100000151 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000151 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at155 [DataModel σ] [StackModel σ] (h : Compiled.Cursor inputMain origin s 0x155) :
    ∃ t, Compiled.Cursor inputMain origin t 0x1b0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x1b0
    (jmp_rel8_effect_step_data 0x100000155 0x59 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000155 0x59 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at157 [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x157)
    (read : DataReadable s (bump headerAddr 1) 4) :
    ∃ t, Compiled.Cursor inputMain origin t 0x15d ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (bump headerAddr 1) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x15d
    (mov_r32_m32_low_effect_step_data 0x100000157 7 (.rip 0x305f34) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000157 7 (.rip 0x305f34) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at15d [DataModel σ] (h : Compiled.Cursor inputMain origin s 0x15d)
    (read : DataReadable s headerAddr 1) :
    ∃ t, Compiled.Cursor inputMain origin t 0x164 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external headerAddr 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x164
    (movzx_r32_m8_effect_step_data 0x10000015d 0 (.rip 0x305f2c) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000015d 0 (.rip 0x305f2c) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.Controller
