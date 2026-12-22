import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFileRegularCountWake
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessSwitchDispatch

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.Schedule (stateWord roundSlot retrySp)
open RunGuardCold (ParkTick ParkReturn ParkHandler)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem waitFields {m n : Ram} {s : Addr} (stack : Direct.FamilyWait4.Stack s)
    (fr : Frame (Kept0 s m) m n) (old : account m)
    (state : ∀ v, stateWord n v = stateWord m v ∨
      (stateWord m v = 3 ∧ stateWord n v = 0)) : account n := by
  apply keptFields old
  · apply fr.mono
    intro p hp
    have := inside (p := p) (.inl hp)
    refine kept0_intro stack (.inl (by omega)) ?_
    intro v hit
    rcases hp with inode | ⟨k,row⟩ | ⟨i,home⟩
    · omega
    · unfold Window at row
      omega
    unfold Window at home
    by_cases le : i.val ≤ v.val <;> omega
  intro v
  unfold active
  rcases state v with same | ⟨zombie,empty⟩
  · rw [same]
  rw [zombie,empty]
  decide

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
