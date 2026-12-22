import Kernel.Proofs.KeyHandoffInteriorUser
import Kernel.Proofs.SlotModelHistorySchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

open SlotModel.SysTransition (IssuedCall DispatchStep AtDispatchEntry)
open SlotModel.TrapLanding.Debug (Physical)

theorem GuardCheck.physical (h : Physical w e sig k x y o) :
    GuardCheck e sig k x y o := by
  rcases h with step | ⟨_,_,db,_,eq⟩
  · exact debug_preserving step
  · have result := debug_entry db
    dsimp only at result
    rw [eq] at result
    exact result

theorem GuardCheck.dispatch (h : DispatchStep w e sig k x y o) :
    GuardCheck e sig k x y o :=
  h.elim GuardCheck.physical kernel_checked

end Kernel.Proofs.Direct.KeyHandoff
