import Harness.Proofs.Broker.TransferLeg
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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

theorem at14d (h : March origin s 0x14d) :
    ∃ t, March origin t 0x150 ∧
      gpr t = setReg (gpr s) 2 ((dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := hop h 0x150
    (mov_r32_r32_rex_effect_step 0x10000014d 0x44 0xd2 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000014d 0x44 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at150 (h : March origin s 0x150) :
    ∃ t, March origin t 0x153 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := hop h 0x153
    (sub_r32_r32_rex_effect_step 0x100000150 0x44 0xf2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000150 0x44 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at153 (h : March origin s 0x153) :
    ∃ t, March origin t 0x155 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 2).toNat < (dword s 5).toNat) := by
  obtain ⟨t,go,e⟩ := hop h 0x155
    (cmp_r32_r32_effect_step 0x100000153 0xea (by decide))
    (cmp_r32_r32_effect_exact 0x100000153 0xea (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 5) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem at155 (h : March origin s 0x155) :
    ∃ t, March origin t 0x158 ∧
      gpr t = setReg (gpr s) 2 ((if cond s 3 then dword s 5 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := hop h 0x158
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x100000155 3 0xd5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x100000155 3 0xd5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at158 (h : March origin s 0x158) :
    ∃ t, March origin t 0x15b ∧
      gpr t = setReg (gpr s) 6 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := hop h 0x15b
    (mov_r32_r32_rex_effect_step 0x100000158 0x44 0xf6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000158 0x44 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at15b (h : March origin s 0x15b) :
    ∃ t, March origin t 0x15e ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 3) := by
  obtain ⟨t,go,e⟩ := hop h 0x15e
    (add_r64_r64_effect_step 0x10000015b 0x48 0xde (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000015b 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at15e (h : March origin s 0x15e) :
    ∃ t, March origin t 0x161 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 9 == 0) := by
  obtain ⟨t,go,e⟩ := hop h 0x161
    (test_r32_r32_rex_effect_step 0x10000015e 0x45 0xc9 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x10000015e 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 9 &&& dword s 9) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem at161 [DataModel σ] (h : March origin s 0x161) :
    ∃ t, March origin t (if cond s 5 then 0x169 else 0x163) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := hop h (if cond s 5 then 0x169 else 0x163)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000161) (jcc_rel8_effect_step 0x100000161 5 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000161) (jcc_rel8_effect_exact 0x100000161 5 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x169 else pcAt 0x163) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at163 (h : March origin s 0x163) :
    ∃ t, March origin t 0x165 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := hop h 0x165
    (xor_r32_r32_effect_step 0x100000163 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000163 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at169 (h : March origin s 0x169) :
    ∃ t, March origin t 0x16e ∧
      gpr t = setReg (gpr s) 0 0x1 := by
  obtain ⟨t,go,e⟩ := hop h 0x16e
    (mov_r32_imm32_effect_step 0x100000169 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000169 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end Binary

end JobChannel.Broker.Linked
