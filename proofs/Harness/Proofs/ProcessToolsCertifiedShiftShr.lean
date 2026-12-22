import Harness.Proofs.ProcessToolsCertifiedAluRegAnd
import Kernel.Proofs.RegLogic

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

armed_rule X86Proofs.shr_r64_cl_effect_step

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Proofs.Direct (pin pin_eq_pinned input BusCpu)
open Kernel.Proofs.Direct.UserStepBus
open JobChannel.Startup
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

section
variable {home : Window.Home} {live : Window.Present}
  {s : Virtual.Cpu home live} {u : BusCpu} {known : Nat → Bool}

private theorem shrRead (h : RegAgree known s u) (hi : BitVec 1) (lo : BitVec 3) :
    (Operand.reg (n := 64) (gprNumber 0 hi lo)).read s =
    (Operand.reg (n := 64) (gprNumber 0 hi lo)).read u :=
  RegLogic.read h _ (gprNumber_zero_lt _ _)

private theorem shrCL (h : RegAgree known s u) :
    (Operand.reg (n := 8) 1).read s = (Operand.reg (n := 8) 1).read u :=
  RegLogic.read h 1 (by decide)

private theorem shrPair (h : RegAgree known s u) (rex m : UInt8)
    (hr : RexWPrefix rex.toBitVec) (mode : modrmMod m = 3) (group : modrmReg m = 5) :
    RegLogic.Pair known (shiftKnown known (shiftCount 64 ((Operand.reg 1 : Operand 8).read s)))
      s u [rex, 0xd3, m] := by
  refine ⟨_, _, (fun {_} {_} => shr_r64_cl_effect_step s.RIP rex m hr mode group),
    (fun {_} {_} => Lib.X86Proofs.shr_r64_cl_effect_step s.RIP rex m hr mode group), ?_⟩
  simp only [shrR64ClEffect, shrR64Effect, shrRead h, shrCL h]
  exact RegLogic.writeReg (gprNumber_zero_lt _ _) (.shr h _ _)
end

private def shrClForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  bytes = [0x49, 0xd3, 0xea] ∧
    next = shiftKnown known (shiftCount 64 ((Operand.reg 1 : Operand 8).read s))

private theorem shrClTransport : SlotTransportFor shrClForm := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨rfl, rfl⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [pin_eq_pinned]
    exact hb
  have regs : RegAgree known s (input e (steppedWith e sig b j)) :=
    (agree.raise (sig j)).regs.bus _
  exact RegLogic.simulate (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    (shrPair regs 0x49 0xea (by decide) rfl rfl)
    boot cov user step event clear mapped ready agree code gstep

private theorem shift1530 : CertAt 0x1530 := by
  apply CertAt.of (forms := shrClForm) shrClTransport
  intro _ _ _ _
  refine ⟨_, ⟨by kernel_rfl, rfl⟩, ?_⟩
  intro b bit
  rw [show ToolsTrace.liveOut 0x1530 = 0 from by kernel_rfl] at bit
  change (0#64).getLsbD b = true at bit
  rw [BitVec.getLsbD_zero] at bit
  contradiction

private def shrEarly : List LogicRow :=
  [.noFlags 0x212 [0xd3, 0xee]
     (fun _ => ⟨_, .shr_r32_cl 0xee rfl rfl⟩),
   .noFlags 0xd71 [0xc1, 0xe9, 0x12]
     (fun _ => ⟨_, .shr_r32_imm8 0xe9 0x12 rfl rfl⟩),
   .noFlags 0xdb0 [0xc1, 0xea, 0xc]
     (fun _ => ⟨_, .shr_r32_imm8 0xea 0xc rfl rfl⟩),
   .noFlags 0xddc [0xc1, 0xea, 0x6]
     (fun _ => ⟨_, .shr_r32_imm8 0xea 0x6 rfl rfl⟩),
   .noFlags 0x10b5 [0x48, 0xc1, 0xe8, 0x3f]
     (fun _ => ⟨_, .shr_r64_imm8 0x48 0xe8 0x3f (by decide) rfl rfl⟩),
   .noFlags 0x12a9 [0x48, 0xc1, 0xea, 0x3]
     (fun _ => ⟨_, .shr_r64_imm8 0x48 0xea 0x3 (by decide) rfl rfl⟩),
   .noFlags 0x1366 [0x48, 0xc1, 0xea, 0x3]
     (fun _ => ⟨_, .shr_r64_imm8 0x48 0xea 0x3 (by decide) rfl rfl⟩),
   .noFlags 0x1466 [0x48, 0xc1, 0xea, 0x3]
     (fun _ => ⟨_, .shr_r64_imm8 0x48 0xea 0x3 (by decide) rfl rfl⟩)]

private def shrLate : List LogicRow :=
  [.noFlags 0x1baa [0xc1, 0xee, 0x6]
     (fun _ => ⟨_, .shr_r32_imm8 0xee 0x6 rfl rfl⟩),
   .noFlags 0x1bc0 [0xc1, 0xee, 0x3]
     (fun _ => ⟨_, .shr_r32_imm8 0xee 0x3 rfl rfl⟩)]

def shiftShr : List Nat :=
  shrEarly.map LogicRow.offset ++ (0x1530 :: shrLate.map LogicRow.offset)

theorem shiftShr_cert (i : Nat) (h : i ∈ shiftShr) : CertAt i := by
  unfold shiftShr at h
  rcases List.mem_append.mp h with earlier | later
  · exact LogicRow.cert (rows := shrEarly) (by kernel_rfl) earlier
  rcases List.mem_cons.mp later with rfl | rest
  · exact shift1530
  exact LogicRow.cert (rows := shrLate) (by kernel_rfl) rest

end JobChannel.HTTPS.Agent.ProcessTools.Certified
