import Kernel.Proofs.FsRunVisit
import Kernel.Proofs.SysTransitionPidFirst
import Kernel.Proofs.ScheduleRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.Direct.SlotModel.SysTransition (PidVisit)
open Kernel.Proofs.Direct.SlotModel.Schedule (Visit)
variable {a h : PlatformState} {l n t : Nat} {entry : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Records.user_stable {p : Addr} (hp : Records p) (i : Fin 16) :
    UserRun.Stable i p := by
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold Records at hp
  omega

theorem RuntimeTables.user_interval (inv : RuntimeTables w a.cpu.external)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k a j h) :
    RuntimeTables w h.cpu.external ∧ SameChannels a.cpu.external h.cpu.external := by
  have frame : Frame Records a.cpu.external h.cpu.external :=
    path.fold (fun _ s => Frame Records a.cpu.external s.cpu.external) (.refl _)
      (fun _ _ _ _ prior _ step => prior.trans (step.frame.mono fun _ hp => hp.user_stable i))
  exact ⟨inv.frame frame,TableBytes.channels (frame.mono fun _ hp => hp.records)⟩

end Kernel.Proofs.Direct.FsRun
