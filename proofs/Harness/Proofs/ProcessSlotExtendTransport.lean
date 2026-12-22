import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

variable {home : Window.Home} {live : Window.Present} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b : PlatformState} {j : Nat} {p : Fin 16}
  {s t : Virtual.Cpu home live} {known : Nat → Bool}

private theorem readable [Bindings] {a : BitVec 64} {n : Nat}
    (boot : Kernel.Spec.Guarantees.Booted pin w e b) (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (agree : Agree p known s (traceWith e sig b j))
    (pos : 0 < n) (span : Window.Span live a.toNat n) :
    DataReadable s a n := by
  refine ⟨?_,span,?_⟩
  · change a.toNat + n ≤ Virtual.ceiling
    have last : a.toNat + (n-1) < Virtual.ceiling := (span (n-1) (by omega)).2.1
    omega
  · intro k hk
    have byte := span k hk
    have same := agree.bytes _ byte
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at same
    rw [same]
    exact Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j))
      user _ (userByteAddress_in_slot (mapped _ byte))

private theorem ExtendSteps.ofEncoding [guest : Bindings] {reg : BitVec 3} {am : AddrMode}
    {n : Nat} {bytes : List UInt8} (steps : ExtendSteps) (hv : am.Valid)
    (enc : ExtendEncoding reg am n bytes) :
    ExtendStep w e sig b j p s t known am n bytes.length bytes := by
  cases enc with
  | plain op n kind hx hb =>
    rw [show (0x0F :: op :: am.modrm reg :: am.tail).length = 3 + am.tail.length by simp; omega]
    rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact steps.movzx_r32_m8 reg am hv hx hb
    · exact steps.movzx_r32_m16 reg am hv hx hb
    · exact steps.movsx_r32_m8 reg am hv hx hb
  | rex op n kind rex hr hx hb =>
    rw [show (rex :: 0x0F :: op :: am.modrm reg :: am.tail).length =
      4 + am.tail.length by simp; omega]
    rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact steps.movzx_r32_m8_rex rex hr reg am hv hx hb
    · exact steps.movzx_r32_m16_rex rex hr reg am hv hx hb
    · exact steps.movsx_r32_m8_rex rex hr reg am hv hx hb
  | dword rex hr hx hb =>
    rw [show (rex :: 0x63 :: am.modrm reg :: am.tail).length = 3 + am.tail.length by simp; omega]
    exact steps.movsxd_r64_m32 rex hr reg am hv hx hb

theorem ExtendSteps.transport (steps : ExtendSteps) : ExtendTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  letI := guest
  obtain ⟨le, reg, am, n, hv, enc, span⟩ := form
  have pos : 0 < n := by
    cases enc with
    | plain op n kind _ _ | rex op n kind _ _ _ _ => rcases kind with h | h | h <;> omega
    | dword => decide
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  have rd := readable boot cov user mapped agree pos span
  obtain ⟨user',clear',root',mapped',agree'⟩ :=
    steps.ofEncoding (guest := guest) (t := t) hv enc boot cov user step event clear root mapped
      ready agree code ⟨rfl,rd⟩ gstep
  exact ⟨user',clear',root',mapped',agree'.mono le⟩

end Harness.Proofs.ProcessSlotTransport
