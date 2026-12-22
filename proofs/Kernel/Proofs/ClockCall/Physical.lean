import Kernel.Proofs.ClockCall.Return

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ClockCall
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

theorem ofReturns (tail : ∀ {w e sig b}, Booted pin w e b →
    ProcessSwitch.AnswerReturns w e sig b) : History := by
  intro w e sig b boot k n first cov
  dsimp only
  intro i j l kj le call next nr
  have sim := ProcessBoundary.replay (sig := sig) boot
  have cv := cov.mono le
  obtain ⟨q,ql,m,ans,reading⟩ := returned (tail boot) boot cv call next nr
  have src := (ProcessBoundary.visit boot (cv.mono (Nat.le_of_lt next.order)) next.start).2
  refine observed sim cv kj next.order ql src.user.cpu.ready.slot.focus.tree ans rfl ?_
  intro ok
  have stamp := (ans.success ok).1.sample
  have user := first.1
  rw [sim.state first.covered] at user
  have early : m < k := by
    apply Nat.lt_of_not_ge
    intro late
    have bad := (reading.kernel k late).symm.trans user
    contradiction
  exact ⟨early,reading.kernel m (Nat.le_refl _),stamp.pc,reading.next,stamp.low,stamp.high⟩

end Kernel.Proofs.Direct.ClockCall
