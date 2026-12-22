import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotForm
import Harness.Proofs.Virtual.Data
import Kernel.Proofs.UserStepBusJump
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem jumpStepOfEffect [guest : Bindings]
    {home : Window.Home} {live : Window.Present}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    {bytes : List UInt8} {preG : Virtual.Cpu home live → Prop}
    {effG : Virtual.Cpu home live → Effect} {effP : BusCpu → Effect}
    (gRun : StepEffect preG (codeRange s.RIP bytes) effG)
    (pRun : letI : Bindings := bindAt e (steppedWith e sig b j)
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      Kernel.Proofs.Direct.UserStepBus.ArmedEffect (fun u => u.RIP = s.RIP)
        (codeRange s.RIP bytes) effP)
    (pre : preG s)
    (same : ∀ u : BusCpu, RegAgree known s u → effG s = effP u)
    (writes : ∀ u, (effP u).writes = [])
    (flags : ∀ u, (effP u).flags = none) :
    JumpStep w e sig b j p s t known bytes := by
  intro boot cov user step event clear mapped ready agree code gstep
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  have r := formStep (guest := guest) (home := home) (live := live) (bytes := bytes)
    (preP := fun u => u.RIP = s.RIP) (effP := effP)
    gRun pRun pre rb.rip.symm (same _ rb)
    (by rw [writes]; simp) (by rw [writes]; simp)
    boot cov user step event clear mapped ready agree code gstep
  have kept : after known (effP (input e x)) = known := by
    funext bit
    simp only [after, flags, ite_self]
  have out := r.2.2.2.2
  rw [kept] at out
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,out⟩

theorem jccRel8Step : JccRel8Step := by
  intro home live guest w e sig b j p s t known cc disp reads target
  exact jumpStepOfEffect (guest := guest) (s := s) (t := t) (known := known)
    (jcc_rel8_effect_step (σ := Virtual.Slot home live) s.RIP cc disp)
    (Kernel.Proofs.Direct.UserStepBus.jcc_rel8_armed
      (inst := bindAt e (steppedWith e sig b j)) live p s.RIP cc disp)
    ⟨rfl,target⟩ (fun _ r => reads.jcc r _ _ _) (fun _ => rfl) (fun _ => rfl)

theorem jccRel32Step : JccRel32Step := by
  intro home live guest w e sig b j p s t known cc disp reads target
  exact jumpStepOfEffect (guest := guest) (s := s) (t := t) (known := known)
    (jcc_rel32_effect_step (σ := Virtual.Slot home live) s.RIP cc disp)
    (Kernel.Proofs.Direct.UserStepBus.jcc_rel32_armed
      (inst := bindAt e (steppedWith e sig b j)) live p s.RIP cc disp)
    ⟨rfl,target⟩ (fun _ r => reads.jcc r _ _ _) (fun _ => rfl) (fun _ => rfl)

theorem jmpRel8Step : JmpRel8Step := by
  intro home live guest w e sig b j p s t known disp target
  exact jumpStepOfEffect (guest := guest) (s := s) (t := t) (known := known)
    (jmp_rel8_effect_step_data (σ := Virtual.Slot home live) s.RIP disp target)
    (Kernel.Proofs.Direct.UserStepBus.jmp_rel8_armed
      (inst := bindAt e (steppedWith e sig b j)) live p s.RIP disp)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem jmpRel32Step : JmpRel32Step := by
  intro home live guest w e sig b j p s t known disp target
  exact jumpStepOfEffect (guest := guest) (s := s) (t := t) (known := known)
    (jmp_rel32_effect_step_data (σ := Virtual.Slot home live) s.RIP disp target)
    (Kernel.Proofs.Direct.UserStepBus.jmp_rel32_armed
      (inst := bindAt e (steppedWith e sig b j)) live p s.RIP disp)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem jumpTransport : JumpTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨encoding,weaken⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  have run : JumpStep (guest := guest) w e sig b j p s t known bytes := by
    cases encoding with
    | jcc8 cc disp reads target =>
      exact jccRel8Step (guest := guest) (s := s) (t := t) cc disp reads target
    | jcc32 cc disp reads target =>
      exact jccRel32Step (guest := guest) (s := s) (t := t) cc disp reads target
    | jmp8 disp target =>
      exact jmpRel8Step (guest := guest) (s := s) (t := t) disp target
    | jmp32 disp target =>
      exact jmpRel32Step (guest := guest) (s := s) (t := t) disp target
  have r := run boot cov user step event clear mapped ready agree code gstep
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.mono weaken⟩

end Harness.Proofs.ProcessSlotTransport
