import Harness.Proofs.ProcessSlotReadAluLift
import Kernel.Proofs.ReadAluCmpM8R8
import Kernel.Proofs.ReadAluCmpMR
import Kernel.Proofs.ReadAluCmpR8M8
import Kernel.Proofs.ReadAluCmpRM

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

theorem cmp_m32_r32_rex : CmpM32R32Rex := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m32_r32_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m32_r32_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMREffect s.RIP (3 + am.tail.length) 32 (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      cmpMREffect s.RIP (3 + am.tail.length) 32 (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [cmpMREffect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_m64_r64 : CmpM64R64 := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m64_r64_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m64_r64
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMREffect s.RIP (3 + am.tail.length) 64 (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      cmpMREffect s.RIP (3 + am.tail.length) 64 (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [cmpMREffect, loaded 64 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_m8_r8_rex : CmpM8R8Rex := by
  intro home live guest w e sig b j p s t known rex hr reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m8_r8_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hr reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m8_r8_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hr reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMREffect s.RIP (3 + am.tail.length) 8 (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      cmpMREffect s.RIP (3 + am.tail.length) 8 (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [cmpMREffect, loaded 8 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_r16_m16 : CmpR16M16 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_r16_m16_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_r16_m16
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpR16M16Effect s.RIP (3 + am.tail.length) (gprNumber 0 0 reg) am s =
      cmpR16M16Effect s.RIP (3 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [cmpR16M16Effect, loaded 16 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_r32_m32 : CmpR32M32 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_r32_m32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_r32_m32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      cmpR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [cmpR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_r32_m32_rex : CmpR32M32Rex := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_r32_m32_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_r32_m32_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      cmpR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [cmpR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_r64_m64 : CmpR64M64 := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_r64_m64_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_r64_m64
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      cmpR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [cmpR64M64Effect, loaded 64 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_r8_m8 : CmpR8M8 := by
  intro home live guest w e sig b j p s t known reg hreg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_r8_m8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg hreg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_r8_m8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg hreg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      cmpR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [cmpR8M8Effect, loaded 8 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem cmp_r8_m8_rex : CmpR8M8Rex := by
  intro home live guest w e sig b j p s t known rex hr reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_r8_m8_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hr reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_r8_m8_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hr reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpR8M8Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      cmpR8M8Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [cmpR8M8Effect, loaded 8 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

end Harness.Proofs.ProcessSlotTransport.ReadAlu
