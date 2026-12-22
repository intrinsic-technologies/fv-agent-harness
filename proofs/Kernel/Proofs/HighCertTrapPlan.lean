import Kernel.Proofs.HighCertTrapSecure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {x : View} {z : Bool}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

def TrapResult (D : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (b : PlatformState) (Q : View → Prop) (c : PlatformState) : Prop :=
  Ready w e c ∧ Trap.Segments c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
    Backing b.cpu.external c.cpu.external ∧ ∃ y, Q y ∧ Matches D y (view c) ∧
      Frame (Resume.StableByte w) y.ram c.cpu.external

theorem TrapResult.trapBacked (h : TrapResult D w e b Q c)
    (hb : UserRun.TrapBacked b.cpu.external) : UserRun.TrapBacked c.cpu.external :=
  fun p hp => h.2.2.2.2.2.1 p (hb p hp)

namespace Guarded

theorem trapResume (p : Trap.Pause z w e sig i b d c o r) (h : Ready w e b)
    (policy : Policy e sig (TrapSecure D J w e sig) D I) (inv : I i b) :
    Ready w e c ∧ Backing b.cpu.external c.cpu.external ∧ I (i+2) c ∧
      Matches D (view b) (view c) := by
  have en : Trap.Interruption w e sig i b d o := .enter p
  have lv : Trap.Interruption w e sig (i+1) d c r := .leave p
  obtain ⟨mid,first⟩ := policy inv (.pause en)
  obtain ⟨last,second⟩ := policy mid (.pause lv)
  obtain ⟨_,ret₁,pre₁⟩ := pauseRetired (D := D) en.replays (trapStores en)
  obtain ⟨_,ret₂,pre₂⟩ := pauseRetired (D := D) lv.replays (trapStores lv)
  have held := (pre₁.trans (first ret₁)).trans (pre₂.trans (second ret₂))
  obtain ⟨post,keep,res⟩ := trapReady p h
  exact ⟨post,keep,last,res.pc,res.regs,res.flags,
    Direct.HighCert.Support.frame h.world p.trip.restore.frame held⟩

end Guarded

end Kernel.Proofs.Direct.SlotModel.HighCert
