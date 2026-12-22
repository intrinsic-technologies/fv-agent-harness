import Harness.Proofs.ServiceDecodeHistoryOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

def bindingCode : Region := ⟨0x3f70, [
    0x48,0x8d,0x3d,0xf9,0x37,0x9e,0x00,0x48,0x8b,0x75,0x90,0x48,0x8b,0x55,0x98,0xe8,
    0x9b,0xc0,0xff,0xff,0x48,0x8b,0x45,0xc0,0x89,0x05,0xe2,0x37,0xde,0x00,0x8b,0x45,
    0xc8,0x89,0x05,0xdd,0x37,0xde,0x00,0x89,0x1d,0xab,0x37,0x8a,0x00,0x44,0x8b,0xbd,
    0x24,0xfe,0xff,0xff,0xeb,0x03,0x45,0x31,0xff,0x44,0x89,0xf8,0x48,0x81,0xc4,0xb8,
    0x01,0x00,0x00,0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem bindingFound : bindingCode.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3fa6 (h : Cursor bindingCode origin s 0x3fa6) :
    ∃ t, Cursor bindingCode origin t 0x3fa9 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3fa9
    (xor_r32_r32_rex_effect_step 0x100003fa6 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003fa6 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem x3fa9 (h : Cursor bindingCode origin s 0x3fa9) :
    ∃ t, Cursor bindingCode origin t 0x3fac ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3fac
    (mov_r32_r32_rex_effect_step 0x100003fa9 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100003fa9 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3fac (h : Cursor bindingCode origin s 0x3fac) :
    ∃ t, Cursor bindingCode origin t 0x3fb3 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x1b8) := by
  obtain ⟨t,go,e⟩ := exec h 0x3fb3
    (add_r64_imm32_effect_step 0x100003fac 0x48 0xc4 0x1b8 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100003fac 0x48 0xc4 0x1b8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout Saving slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem bindingRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting bindingCode s t 0x3fb3 6 after verdict) : ∃ u, Back s u after verdict := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x3fb4 1
    (pop_r64_effect_step_data 0x100003fb3 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100003fb3 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x3fb6 2
    (pop_r64_rex_effect_step_data 0x100003fb4 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fb4 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x3fb8 2
    (pop_r64_rex_effect_step_data 0x100003fb6 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fb6 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x3fba 2
    (pop_r64_rex_effect_step_data 0x100003fb8 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fb8 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x3fbc 2
    (pop_r64_rex_effect_step_data 0x100003fba 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fba 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x3fbd 1
    (pop_r64_effect_step_data 0x100003fbc 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100003fbc 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode
