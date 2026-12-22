import Kernel.Proofs.FamilyExecPreArgvIter
import Kernel.Proofs.FamilyExecPreLoopStep

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem keep_nextE {m n : Ram}
    (fr : Frame (fun p => ¬ Window 0x210b14 4 p ∧ ¬ Window 0x210b18 8 p ∧
      ¬ Window 0x211b20 0x100 p) m n) : Frame LoopKeep m n :=
  fr.mono fun p hp => by
    unfold Window
    rcases hp with hp | hp
    · unfold ExecWin Window at hp
      omega
    · unfold Window at hp
      omega

theorem LoopMem.nextE {i : Fin 16} {rs : Direct.ProcessRun.Regs} {m n : Ram} (h : LoopMem i rs m)
    (fr : Frame (fun p => ¬ Window 0x210b14 4 p ∧ ¬ Window 0x210b18 8 p ∧
      ¬ Window 0x211b20 0x100 p) m n)
    (len : (memLoad n 0x210b18 64).toNat ≤ 0x1000) : LoopMem i rs n := by
  refine h.step (keep_nextE fr) len fun j hj => ?_
  rw [fr _ (by have := slot_byte j hj; unfold Window; omega)]
  exact h.present j hj

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
