import Harness.Proofs.ProcessSlotReadAluLift
import Kernel.Proofs.ReadAluAddRM
import Kernel.Proofs.ReadAluAndRM
import Kernel.Proofs.ReadAluOrR8M8
import Kernel.Proofs.ReadAluOrRM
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

theorem add_r32_m32 : AddR32M32 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.add_r32_m32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.add_r32_m32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : addR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      addR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [addR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem add_r32_m32_rex : AddR32M32Rex := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.add_r32_m32_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.add_r32_m32_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : addR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      addR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [addR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem and_r32_m32_rex : AndR32M32Rex := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.and_r32_m32_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.and_r32_m32_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : andR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      andR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [andR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem or_r32_m32 : OrR32M32 := by
  intro home live guest w e sig b j p s t known reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.or_r32_m32_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.or_r32_m32
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : orR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      orR32M32Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [orR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem or_r8_m8 : OrR8M8 := by
  intro home live guest w e sig b j p s t known reg hreg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.or_r8_m8_effect_step_data (σ := Virtual.Slot home live) s.RIP
      reg hreg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.or_r8_m8
    (inst := inst) (live := live) (i := p) u (slotSpace p live) reg hreg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : orR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am s =
      orR8M8Effect s.RIP (2 + am.tail.length) (gprNumber 0 0 reg) am z := by
    simp only [orR8M8Effect, loaded 8 rfl,
      ReadAlu.reg agree (gprNumber 0 0 reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

theorem sub_r32_m32_rex : SubR32M32Rex := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
  refine ofPhysical slotSpan
    (X86Proofs.sub_r32_m32_rex_effect_step_data (σ := Virtual.Slot home live) s.RIP
      rex hrex reg am hv hx hb) ?_ (single rfl (gprNumber_zero_lt _ _))
  intro inst u z agree loaded
  unfold offsetBy at loaded
  have run := Kernel.Proofs.Direct.UserStepBus.ReadAlu.sub_r32_m32_rex
    (inst := inst) (live := live) (i := p) u (slotSpace p live) rex hrex reg am hv hx hb
  have rip : s.RIP = u.RIP := agree.rip
  rw [← rip] at run
  have same : subR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      subR32M32Effect s.RIP (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am z := by
    simp only [subR32M32Effect, loaded 32 rfl,
      ReadAlu.reg agree (gprNumber 0 (rexR rex.toBitVec) reg) (gprNumber_zero_lt _ _)]
  rw [same]
  exact run

end Harness.Proofs.ProcessSlotTransport.ReadAlu
