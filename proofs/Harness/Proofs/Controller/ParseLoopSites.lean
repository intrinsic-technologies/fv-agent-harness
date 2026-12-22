import Harness.Proofs.Controller.ParseCode
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.NopMem.Triple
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

theorem at4fd [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x4fd)
    (read : DataReadable s (seenAddr) 4) :
    ∃ t, Compiled.Cursor parseCode origin t 0x504 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (seenAddr) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x504
    (mov_r32_m32_effect_step_data 0x1000004fd 0x44 (by decide) 4 (.rip 0x1afc) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x1000004fd 0x44 (by decide) 4 (.rip 0x1afc) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at504 (h : Compiled.Cursor parseCode origin s 0x504) :
    ∃ t, Compiled.Cursor parseCode origin t 0x507 ∧
      gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x507
    (xor_r32_r32_rex_effect_step 0x100000504 0x45 0xf6 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000504 0x45 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at507 (h : Compiled.Cursor parseCode origin s 0x507) :
    ∃ t, Compiled.Cursor parseCode origin t 0x50c ∧
      gpr t = setReg (gpr s) 3 0x1 := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x50c
    (mov_r32_imm32_effect_step 0x100000507 0xbb (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000507 0xbb (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem at50c (h : Compiled.Cursor parseCode origin s 0x50c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x513 ∧
      gpr t = setReg (gpr s) 10 itemsAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x513
    (lea_r64_effect_step 0x10000050c 0x4c (by decide) 2 (.rip 0x301afd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000050c 0x4c (by decide) 2 (.rip 0x301afd) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

theorem at513 (h : Compiled.Cursor parseCode origin s 0x513) :
    ∃ t, Compiled.Cursor parseCode origin t 0x51a ∧
      gpr t = setReg (gpr s) 11 replyAddr := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x51a
    (lea_r64_effect_step 0x100000513 0x4c (by decide) 3 (.rip 0x201af6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000513 0x4c (by decide) 3 (.rip 0x201af6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

theorem at51a (h : Compiled.Cursor parseCode origin s 0x51a) :
    ∃ t, Compiled.Cursor parseCode origin t 0x51c ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x51c
    (xor_r32_r32_effect_step 0x10000051a 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x10000051a 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at51c (h : Compiled.Cursor parseCode origin s 0x51c) :
    ∃ t, Compiled.Cursor parseCode origin t 0x520 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x520
    (nop_m_effect_step 0x10000051c [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x10000051c [] (by decide) (by decide) (.base 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at520 (h : Compiled.Cursor parseCode origin s 0x520) :
    ∃ t, Compiled.Cursor parseCode origin t 0x522 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 3) == (dword s 7)) := by
  obtain ⟨t,go,e⟩ := Compiled.exec h 0x522
    (cmp_r32_r32_effect_step 0x100000520 0xfb (by decide))
    (cmp_r32_r32_effect_exact 0x100000520 0xfb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) (dword s 7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at522 [DataModel σ] (h : Compiled.Cursor parseCode origin s 0x522) :
    ∃ t, Compiled.Cursor parseCode origin t (if cond s 5 then 0x530 else 0x524) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Compiled.exec h (if cond s 5 then 0x530 else 0x524)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000522) (jcc_rel8_effect_step 0x100000522 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000522) (jcc_rel8_effect_exact 0x100000522 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x530 else pcAt 0x524) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end JobChannel.Controller
