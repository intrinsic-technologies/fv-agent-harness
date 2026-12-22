import Kernel.Proofs.UserFaultLeafFinal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CanResume FastResult ExitRecord procWord Reloaded)
open Kernel.Proofs.Direct.SysTransition.FromTrap (SysretTick sysretUser)
open Kernel.Proofs.Direct.UserRun (UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l j : Nat}
  {b f a c : PlatformState} {v : Fin 16} {fs ret : Addr} {o : StepObs}

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l j : Nat}
  {b f a c : PlatformState} {v : Fin 16} {fs ret : Addr} {o : StepObs}

def SavedPhys (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16)
    (fw : Addr) : Check := fun j a c o =>
  RunGuardCold.FaultRichTick w e sig j a c o ∨
    (SysretTick w e sig v fw j a c o ∧ RunGuardCold.FaultInstallEffect e sig j a c o)

theorem SavedPhys.typed {fw : Addr} (h : SavedPhys w e sig v fw j a c o) : SavedStep w e sig v fw j a c o := by
  rcases h with r | s
  · exact .inl r.1
  · exact .inr (.inl s.1)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
