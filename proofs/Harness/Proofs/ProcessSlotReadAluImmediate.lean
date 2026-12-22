import Harness.Proofs.ProcessSlotReadAluLift
import Kernel.Proofs.ReadAluCmpM8Imm8
import Kernel.Proofs.ReadAluCmpMImm32
import Kernel.Proofs.ReadAluCmpMImm8
import Kernel.Proofs.ReadAluTestM8Imm8
import Kernel.Proofs.ReadAluTestMImm32

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessSlotTransport.ReadAlu
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Proofs.Direct (pin)
open Kernel.Proofs.Direct.UserStepBus (viewOf)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem cmp_m16_imm8 : CmpM16Imm8 := by
  intro home live guest w e sig b j p s t known am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m16_imm8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m16_imm8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm8Effect s.RIP (4 + am.tail.length) 16 am imm s =
      cmpMImm8Effect s.RIP (4 + am.tail.length) 16 am imm z := by
    simp only [cmpMImm8Effect, loaded 16 rfl]
  rw [same]
  exact run

theorem cmp_m16_imm8_rex : CmpM16Imm8Rex := by
  intro home live guest w e sig b j p s t known rex hrex am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m16_imm8_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m16_imm8_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm8Effect s.RIP (5 + am.tail.length) 16 am imm s =
      cmpMImm8Effect s.RIP (5 + am.tail.length) 16 am imm z := by
    simp only [cmpMImm8Effect, loaded 16 rfl]
  rw [same]
  exact run

theorem cmp_m32_imm32 : CmpM32Imm32 := by
  intro home live guest w e sig b j p s t known am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m32_imm32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m32_imm32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm32Effect s.RIP (6 + am.tail.length) 32 am imm s =
      cmpMImm32Effect s.RIP (6 + am.tail.length) 32 am imm z := by
    simp only [cmpMImm32Effect, loaded 32 rfl]
  rw [same]
  exact run

theorem cmp_m32_imm8 : CmpM32Imm8 := by
  intro home live guest w e sig b j p s t known am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m32_imm8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m32_imm8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm8Effect s.RIP (3 + am.tail.length) 32 am imm s =
      cmpMImm8Effect s.RIP (3 + am.tail.length) 32 am imm z := by
    simp only [cmpMImm8Effect, loaded 32 rfl]
  rw [same]
  exact run

theorem cmp_m32_imm8_rex : CmpM32Imm8Rex := by
  intro home live guest w e sig b j p s t known rex hrex am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m32_imm8_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m32_imm8_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm8Effect s.RIP (4 + am.tail.length) 32 am imm s =
      cmpMImm8Effect s.RIP (4 + am.tail.length) 32 am imm z := by
    simp only [cmpMImm8Effect, loaded 32 rfl]
  rw [same]
  exact run

theorem cmp_m64_imm32 : CmpM64Imm32 := by
  intro home live guest w e sig b j p s t known rex hrex am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m64_imm32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m64_imm32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm32Effect s.RIP (7 + am.tail.length) 64 am imm s =
      cmpMImm32Effect s.RIP (7 + am.tail.length) 64 am imm z := by
    simp only [cmpMImm32Effect, loaded 64 rfl]
  rw [same]
  exact run

theorem cmp_m64_imm8 : CmpM64Imm8 := by
  intro home live guest w e sig b j p s t known rex hrex am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m64_imm8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m64_imm8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMImm8Effect s.RIP (4 + am.tail.length) 64 am imm s =
      cmpMImm8Effect s.RIP (4 + am.tail.length) 64 am imm z := by
    simp only [cmpMImm8Effect, loaded 64 rfl]
  rw [same]
  exact run

theorem cmp_m8_imm8 : CmpM8Imm8 := by
  intro home live guest w e sig b j p s t known am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m8_imm8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m8_imm8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec s =
      cmpM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec z := by
    simp only [cmpM8Imm8Effect, loaded 8 rfl]
  rw [same]
  exact run

theorem cmp_m8_imm8_rex : CmpM8Imm8Rex := by
  intro home live guest w e sig b j p s t known rex hr am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m8_imm8_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hr am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m8_imm8_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hr am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec s =
      cmpM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec z := by
    simp only [cmpM8Imm8Effect, loaded 8 rfl]
  rw [same]
  exact run

theorem test_m32_imm32 : TestM32Imm32 := by
  intro home live guest w e sig b j p s t known am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.test_m32_imm32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.test_m32_imm32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : testMImm32Effect s.RIP (6 + am.tail.length) 32 am imm s =
      testMImm32Effect s.RIP (6 + am.tail.length) 32 am imm z := by
    simp only [testMImm32Effect, loaded 32 rfl]
  rw [same]
  exact run

theorem test_m8_imm8 : TestM8Imm8 := by
  intro home live guest w e sig b j p s t known am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.test_m8_imm8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.test_m8_imm8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : testM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec s =
      testM8Imm8Effect s.RIP (3 + am.tail.length) am imm.toBitVec z := by
    simp only [testM8Imm8Effect, loaded 8 rfl]
  rw [same]
  exact run

theorem test_m8_imm8_rex : TestM8Imm8Rex := by
  intro home live guest w e sig b j p s t known rex hr am hv hx hb imm
  refine ofPhysical slotSpan
    (X86Proofs.test_m8_imm8_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hr am hv hx hb imm) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.test_m8_imm8_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hr am hv hx hb imm
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : testM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec s =
      testM8Imm8Effect s.RIP (4 + am.tail.length) am imm.toBitVec z := by
    simp only [testM8Imm8Effect, loaded 8 rfl]
  rw [same]
  exact run

end Harness.Proofs.ProcessSlotTransport.ReadAlu
