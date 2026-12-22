import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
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

theorem at5eb (h : Compiled.Cursor parseCode origin s 0x5eb) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5ed ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 0 == 0) ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5ed
    (test_r32_r32_effect_step 0x1000005eb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000005eb 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    unfold CoreTransfer.cond; rw [condHolds_5,condHolds_4,z,BitVec.and_self]; exact ⟨rfl,rfl⟩

theorem at5ed (h : Compiled.Cursor parseCode origin s 0x5ed) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5f0 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 1)) ∧
      cond t 4 = cond s 4 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5f0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000005ed 5 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000005ed 5 0xc1 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

theorem at5f0 (h : Compiled.Cursor parseCode origin s 0x5f0) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5f4 ∧
      gpr t = setReg (gpr s) 13 ((if cond s 4 then dword s 0 else dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5f4
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x1000005f0 4 0x44 (by decide) 0xe8 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x1000005f0 4 0x44 (by decide) 0xe8 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at5f4 (h : Compiled.Cursor parseCode origin s 0x5f4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5f7 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 + dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5f7
    (add_r32_r32_rex_effect_step 0x1000005f4 0x41 0xdd (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x1000005f4 0x41 0xdd (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at5f7 (h : Compiled.Cursor parseCode origin s 0x5f7) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5fa ∧
      gpr t = setReg (gpr s) 3 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5fa
    (mov_r32_r32_rex_effect_step 0x1000005f7 0x44 0xeb (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000005f7 0x44 0xeb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem at5fa (h : Compiled.Cursor parseCode origin s 0x5fa) :
    ∃ t, Compiled.Cursor parseCode origin t 0x5fc ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x5fc
    (test_r8_r8_effect_step 0x1000005fa 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000005fa 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at5fc [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x5fc) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x556 else 0x602) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x556 else 0x602)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000005fc) (jcc_rel32_effect_step 0x1000005fc 5 0xffffff54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000005fc) (jcc_rel32_effect_exact 0x1000005fc 5 0xffffff54) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x556 else pcAt 0x602) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
