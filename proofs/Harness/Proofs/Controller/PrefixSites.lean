import Harness.Proofs.Controller.FirstCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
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

theorem at56 (h : Compiled.Cursor prefixCode origin s 0x56) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x58 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x58
    (test_r32_r32_effect_step 0x100000056 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000056 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at58 [DataModel σ] (h : Compiled.Cursor prefixCode origin s 0x58) :
    ∃ t, Compiled.Cursor prefixCode origin t (if cond s 4 then 0x448 else 0x5e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 4 then 0x448 else 0x5e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000058) (jcc_rel32_effect_step 0x100000058 4 0x3ea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000058) (jcc_rel32_effect_exact 0x100000058 4 0x3ea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x448 else pcAt 0x5e) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at5e (h : Compiled.Cursor prefixCode origin s 0x5e) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x63 ∧
      gpr t = setReg (gpr s) 3 0x1fffffb := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x63
    (mov_r32_imm32_effect_step 0x10000005e 0xbb (by decide) 0x1fffffb)
    (mov_r32_imm32_effect_exact 0x10000005e 0xbb (by decide) 0x1fffffb)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem at67 [DataModel σ] [StackModel σ] (h : Compiled.Cursor prefixCode origin s 0x67) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x88 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x88
    (jmp_rel8_effect_step_data 0x100000067 0x1f (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000067 0x1f (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at88 [DataModel σ] (h : Compiled.Cursor prefixCode origin s 0x88)
    (read : DataReadable s usedAddr 4) :
    ∃ t, Compiled.Cursor prefixCode origin t 0x8f ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external usedAddr 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x8f
    (mov_r32_m32_effect_step_data 0x100000088 0x44 (by decide) 7 (.rip 0x1f75) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100000088 0x44 (by decide) 7 (.rip 0x1f75) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

end JobChannel.Controller
