import Harness.Proofs.Broker.CryptoCode
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Shr.Generated.Cl.Triple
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

theorem at1d5 (h : Cursor sealCode origin s 0x1d5) :
    ∃ t, Cursor sealCode origin t 0x1dc ∧
      gpr t = setReg (gpr s) 2 0x100003056 := by
  obtain ⟨t,go,e⟩ := exec h 0x1dc
    (lea_r64_effect_step 0x1000001d5 0x48 (by decide) 2 (.rip 0x2e7a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001d5 0x48 (by decide) 2 (.rip 0x2e7a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at1dc (h : Cursor sealCode origin s 0x1dc) :
    ∃ t, Cursor sealCode origin t 0x1de ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x1de
    (xor_r32_r32_effect_step 0x1000001dc 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000001dc 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1de (h : Cursor sealCode origin s 0x1de) :
    ∃ t, Cursor sealCode origin t 0x1e0 ∧
      gpr t = setReg (gpr s) 7 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x1e0
    (mov_r32_r32_effect_step 0x1000001de 0xf7 (by decide))
    (mov_r32_r32_effect_exact 0x1000001de 0xf7 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at1e0 (h : Cursor sealCode origin s 0x1e0) :
    ∃ t, Cursor sealCode origin t 0x1e2 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 >>> shiftCount 32 (octet s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x1e2
    (shr_r32_cl_effect_step 0x1000001e0 0xef (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x1000001e0 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at1e5 (h : Cursor sealCode origin s 0x1e5) :
    ∃ t, Cursor sealCode origin t 0x1e9 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 8) := by
  obtain ⟨t,go,e⟩ := exec h 0x1e9
    (add_r64_imm8_effect_step 0x1000001e5 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000001e5 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at1e9 (h : Cursor sealCode origin s 0x1e9) :
    ∃ t, Cursor sealCode origin t 0x1ec ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x1ec
    (inc_r64_effect_step 0x1000001e9 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000001e9 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at1ec (h : Cursor sealCode origin s 0x1ec) :
    ∃ t, Cursor sealCode origin t 0x1f0 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 1) == 0x20) := by
  obtain ⟨t,go,e⟩ := exec h 0x1f0
    (cmp_r64_imm8_effect_step 0x1000001ec 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000001ec 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) 0x20 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at1f0 [DataModel σ] (h : Cursor sealCode origin s 0x1f0) :
    ∃ t, Cursor sealCode origin t (if cond s 5 then 0x1de else 0x1f2) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x1de else 0x1f2)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001f0) (jcc_rel8_effect_step 0x1000001f0 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001f0) (jcc_rel8_effect_exact 0x1000001f0 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x1de else pcAt 0x1f2) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

end Binary

end JobChannel.Broker.Linked
