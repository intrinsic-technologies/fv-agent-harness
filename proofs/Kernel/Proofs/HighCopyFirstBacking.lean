import Kernel.Proofs.NicAdminMacReduction
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.BootContinuationBeforeScrub

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootLayout
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RunGuardCold

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem firstPresent (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    {i : Nat} : ∀ {j : Nat}, i ≤ j → j ≤ k → ∀ p,
      (peek (traceWith e sig b i).cpu.external p).isSome →
      (peek (traceWith e sig b j).cpu.external p).isSome := by
  intro j
  induction j with
  | zero =>
    intro le _
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact fun _ h => h
  | succ j ih =>
    intro le hj p hp
    rcases Nat.lt_or_ge i (j+1) with lt | ge
    · have log := (NicAdmin.Mac.bootEvidence hb sig).checks (n := j)
        (fun t ht => first.2 t (by omega))
      exact SlotModel.HighCert.replayPresent log.success log.cpu p
        (ih (by omega) (by omega) p hp)
    · obtain rfl : i = j+1 := by omega
      exact hp

theorem firstWriteBacking {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat} (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    FlowCert.DmaBacked (traceWith e sig b k).cpu.external ∧
    HighCopy.PoolBacked (traceWith e sig b k).cpu.external ∧
    ∀ i, UserRun.SlotBacked (traceWith e sig b k).cpu.external i := by
  obtain ⟨i,x,_,lo,reset⟩ := KeyHandoff.before_user (b := b)
    (BootPair.resetPlan hb sig).toPrefix rfl covered_zero (fun step => step.kernel)
    (Nat.zero_le k) first.1
  have dma : FlowCert.DmaBacked (traceWith e sig b i).cpu.external := by
    rw [reset.state]
    exact reset.post.2.2.2.1
  refine ⟨fun p hp => firstPresent hb first lo (Nat.le_refl _) p (dma p hp),
    fun p hp => firstPresent hb first (Nat.zero_le k) (Nat.le_refl _) p
      (HighCopy.PoolBacked.boot hb p hp),
    fun j p hp => firstPresent hb first (Nat.zero_le k) (Nat.le_refl _) p
      (UserRun.SlotBacked.boot hb j p hp)⟩

end Kernel.Proofs.Direct.BootLayout
