import Kernel.Proofs.RunServicePolicy
import Kernel.Proofs.HighCertSlotScheduled

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs}
  {live : List RxCompletion} {c : RxCompletion}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {m : Ram} {slot : Fin 16} {va a : Addr} {n : Nat}

theorem input_away {p : Addr} (input : DmaRun.InputByte p) : ¬ RxRegion p := by
  unfold DmaRun.InputByte at input
  unfold RxRegion
  omega

theorem input_config {p : Addr} (input : DmaRun.InputByte p) : ¬ NicBar.ConfigBytes p := by
  unfold DmaRun.InputByte at input
  unfold NicBar.ConfigBytes Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Preserves.slotTrace (trace : SlotModel.HighCert.Trace D J w e sig k x y o)
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (ctrl : ∀ p v, J p v → ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p) : Preserves e sig k x y o :=
  .logged trace.quiet.1.2.2 trace.replays (fun _ _ => trace.journal) away ctrl

theorem Active.copy (inv : Active e sig b h live k x)
    (path : Span e sig (SlotModel.HighCert.Trace D J w e sig) k x j y)
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (ctrl : ∀ p v, J p v → ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p) :
    Active e sig b h live j y ∧ ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external :=
  inv.through (path.map fun _ _ _ _ _ trace => .slotTrace trace away ctrl)

theorem Active.slot_policy
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (ctrl : ∀ p v, J p v → ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p)
    (footprint : ∀ p, HighCert.Held D p → DmaRun.InputByte p ∨ ∃ d ∈ live, Held d p) :
    HighCert.Policy e sig (SlotModel.HighCert.Trace D J w e sig) D (Active e sig b h live) :=
  Running.policy (fun trace => ⟨trace.edge,.slotTrace trace away ctrl⟩) footprint

theorem Active.tx_policy (low : 0x1620000 ≤ a.toNat) (high : a.toNat+n ≤ 0x1630000) :
    HighCert.Policy e sig
      (SlotModel.HighCert.Trace (Window a.toNat n) (HighCopy.TxLog m slot va a n) w e sig)
      (Window a.toNat n) (Active e sig b h live) := by
  apply Active.slot_policy (txLog_away low high) (txLog_ctrl low high)
  intro p hp
  have span := hp.2
  unfold Window at span
  exact .inl (.inr (.inr (.inr (by omega))))

end Kernel.Proofs.Direct.RunService
