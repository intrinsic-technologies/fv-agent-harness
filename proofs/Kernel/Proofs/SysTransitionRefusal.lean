import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.SysTransitionTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n : Nat} {b c d : PlatformState} {i : Fin 16} {ip r : Addr}

structure ScheduledAnswer (w : InitialWorld) (e : PlatformEnv) (s : TraceStates)
    (j : Nat) (i : Fin 16) (r : Addr) (d : PlatformState) : Prop where
  selected : SlotModel.Selected w e i d
  data : UserAccess.OrdinaryData d.cpu
  answer : AnswerAt s j i (view (s (j+1))) r (view d)

abbrev RefusedAt (w : InitialWorld) (e : PlatformEnv) (s : TraceStates)
    (j : Nat) (i : Fin 16) (d : PlatformState) :=
  ScheduledAnswer w e s j i denied d

theorem ScheduledAnswer.saved {s : TraceStates} (p : RefusedAt w e s j i d) :
    DeniedAtSchedule i (view d) := ⟨p.answer.toAtSchedule,p.answer.words.result⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
