import Kernel.Proofs.TrapLandingSyscall
import Kernel.Proofs.SysTransitionFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.TrapLanding (CallClean call_clean)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n j : Nat} {b c d z : PlatformState} {s : TraceStates} {ip : Addr} {i : Fin 16}
  {o : StepObs}

noncomputable abbrev debugOutput (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (c : PlatformState) :=
  let a := raiseSignal (sig k) c
  (complete e a (UserFault.debugResult e a)).1

def DebugStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TrapLanding.Debug.Step w e sig k a c o ∨ KernelChecked w e sig k a c o

namespace DebugStep
variable (h : DebugStep w e sig k b c o)
include h

theorem root : c.cpu.CR3 = b.cpu.CR3 := h.elim TrapLanding.Debug.Step.root KernelChecked.root

end DebugStep

end Kernel.Proofs.Direct.SlotModel.SysTransition
