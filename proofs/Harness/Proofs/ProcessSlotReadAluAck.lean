import Harness.Proofs.ProcessSlotReadAluLift
import Kernel.Proofs.ReadAluAddRM
import Kernel.Proofs.ReadAluAndRM
import Kernel.Proofs.ReadAluCmpMR
import Kernel.Proofs.ReadAluSubRM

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

theorem cmp_m32_r32 : CmpM32R32 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.cmp_m32_r32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (noWrites rfl)
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m32_r32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : cmpMREffect s.RIP (2 + am.tail.length) 32 (gprNumber 0 0 reg) am s =
      cmpMREffect s.RIP (2 + am.tail.length) 32 (gprNumber 0 0 reg) am z := by
    simp only [cmpMREffect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem add_r64_m64 : AddR64M64 := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.add_r64_m64_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.add_r64_m64
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : addR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      addR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [addR64M64Effect, loaded 64 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem sub_r32_m32 : SubR32M32 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.sub_r32_m32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.sub_r32_m32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : subR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      subR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [subR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem sub_r64_m64 : SubR64M64 := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.sub_r64_m64_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.sub_r64_m64
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : subR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      subR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [subR64M64Effect, loaded 64 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem and_r32_m32 : AndR32M32 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.and_r32_m32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.and_r32_m32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : andR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      andR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [andR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

end Harness.Proofs.ProcessSlotTransport.ReadAlu
