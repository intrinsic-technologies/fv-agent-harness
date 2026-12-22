import Kernel.Proofs.TrapLandingRequest
import Kernel.Proofs.SlotModelRequest
import Kernel.Proofs.TrapLandingCleanCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
variable {rx : Rx} {sig : SignalSchedule} {k h j l : Nat} {o : StepObs} {ip : Addr}
variable {b c d x y : PlatformState} {t u : BusCpu}

def NetworkStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => Physical w e sig k x y o ∨ SysTransition.RequestStep w e sig k x y o

namespace NetworkStep
variable (a : NetworkStep w e sig k x c o)
include a

theorem priv : x.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  a.elim Physical.priv fun p => p.kernel.priv

theorem root : c.cpu.CR3 = x.cpu.CR3 := a.elim Physical.root fun p => p.kernel.root

theorem guards : Frame SysTransition.GuardBytes x.cpu.external c.cpu.external :=
  a.elim (fun p => p.passage.inputs.mono fun _ hp => hp.input) fun p => p.guards

end NetworkStep

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
