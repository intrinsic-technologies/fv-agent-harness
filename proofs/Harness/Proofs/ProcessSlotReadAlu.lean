import Harness.Proofs.ProcessSlotReadAluAck
import Harness.Proofs.ProcessSlotReadAluArith
import Harness.Proofs.ProcessSlotReadAluCompare
import Harness.Proofs.ProcessSlotReadAluImmediate
import Harness.Proofs.ProcessPinned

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

theorem encodingStep {home : Window.Home} {live : Window.Present}
    [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} {am : AddrMode} {len count : Nat} {bytes : List UInt8} {eff : Effect}
    (form : Encoding s am len count bytes eff) :
    Step (guest := guest) w e sig b j p s t known am len count bytes eff := by
  cases form with
  | cmp_m32_r32 reg am hv hx hb =>
      exact cmp_m32_r32 reg am hv hx hb
  | add_r64_m64 rex hrex reg am hv hx hb =>
      exact add_r64_m64 rex hrex reg am hv hx hb
  | sub_r32_m32 reg am hv hx hb =>
      exact sub_r32_m32 reg am hv hx hb
  | sub_r64_m64 rex hrex reg am hv hx hb =>
      exact sub_r64_m64 rex hrex reg am hv hx hb
  | and_r32_m32 reg am hv hx hb =>
      exact and_r32_m32 reg am hv hx hb
  | add_r32_m32 reg am hv hx hb =>
      exact add_r32_m32 reg am hv hx hb
  | add_r32_m32_rex rex hrex reg am hv hx hb =>
      exact add_r32_m32_rex rex hrex reg am hv hx hb
  | and_r32_m32_rex rex hrex reg am hv hx hb =>
      exact and_r32_m32_rex rex hrex reg am hv hx hb
  | cmp_m16_imm8 am hv hx hb imm =>
      exact cmp_m16_imm8 am hv hx hb imm
  | cmp_m16_imm8_rex rex hrex am hv hx hb imm =>
      exact cmp_m16_imm8_rex rex hrex am hv hx hb imm
  | cmp_m32_imm32 am hv hx hb imm =>
      exact cmp_m32_imm32 am hv hx hb imm
  | cmp_m32_imm8 am hv hx hb imm =>
      exact cmp_m32_imm8 am hv hx hb imm
  | cmp_m32_imm8_rex rex hrex am hv hx hb imm =>
      exact cmp_m32_imm8_rex rex hrex am hv hx hb imm
  | cmp_m32_r32_rex rex hrex reg am hv hx hb =>
      exact cmp_m32_r32_rex rex hrex reg am hv hx hb
  | cmp_m64_imm32 rex hrex am hv hx hb imm =>
      exact cmp_m64_imm32 rex hrex am hv hx hb imm
  | cmp_m64_imm8 rex hrex am hv hx hb imm =>
      exact cmp_m64_imm8 rex hrex am hv hx hb imm
  | cmp_m64_r64 rex hrex reg am hv hx hb =>
      exact cmp_m64_r64 rex hrex reg am hv hx hb
  | cmp_m8_imm8 am hv hx hb imm =>
      exact cmp_m8_imm8 am hv hx hb imm
  | cmp_m8_imm8_rex rex hr am hv hx hb imm =>
      exact cmp_m8_imm8_rex rex hr am hv hx hb imm
  | cmp_m8_r8_rex rex hr reg am hv hx hb =>
      exact cmp_m8_r8_rex rex hr reg am hv hx hb
  | cmp_r16_m16 reg am hv hx hb =>
      exact cmp_r16_m16 reg am hv hx hb
  | cmp_r32_m32 reg am hv hx hb =>
      exact cmp_r32_m32 reg am hv hx hb
  | cmp_r32_m32_rex rex hrex reg am hv hx hb =>
      exact cmp_r32_m32_rex rex hrex reg am hv hx hb
  | cmp_r64_m64 rex hrex reg am hv hx hb =>
      exact cmp_r64_m64 rex hrex reg am hv hx hb
  | cmp_r8_m8 reg hreg am hv hx hb =>
      exact cmp_r8_m8 reg hreg am hv hx hb
  | cmp_r8_m8_rex rex hr reg am hv hx hb =>
      exact cmp_r8_m8_rex rex hr reg am hv hx hb
  | or_r32_m32 reg am hv hx hb =>
      exact or_r32_m32 reg am hv hx hb
  | or_r8_m8 reg hreg am hv hx hb =>
      exact or_r8_m8 reg hreg am hv hx hb
  | sub_r32_m32_rex rex hrex reg am hv hx hb =>
      exact sub_r32_m32_rex rex hrex reg am hv hx hb
  | test_m32_imm32 am hv hx hb imm =>
      exact test_m32_imm32 am hv hx hb imm
  | test_m8_imm8 am hv hx hb imm =>
      exact test_m8_imm8 am hv hx hb imm
  | test_m8_imm8_rex rex hr am hv hx hb imm =>
      exact test_m8_imm8_rex rex hr am hv hx hb imm

theorem transport : Transport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨am,len,count,eff,enc,pre,subset⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  obtain ⟨u,c,r,m,a⟩ := encodingStep (guest := guest) (s := s) (t := t) (w := w)
    (e := e) (sig := sig) (b := b) (j := j) (p := p) (known := known) enc
    boot cov user step event clear root mapped ready agree code pre gstep
  exact ⟨u,c,r,m,Agree.mono subset a⟩

end Harness.Proofs.ProcessSlotTransport.ReadAlu
