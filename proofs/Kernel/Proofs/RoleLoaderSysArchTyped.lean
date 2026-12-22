import Kernel.Proofs.RoleLoaderSysArchFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def BaseStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => StartLog w e sig k a c o ∧
    (SlotModel.KernelInterruption w e sig k a c o ∨ Control w e sig k a c o)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {gs : Bool} {v : Addr}

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.SysArch (Good ToBase acceptedToBase)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def ArchStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => PidStep w e sig k a c o ∨ Registry.PC.protect (Schedule.BaseStep w e sig) k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem ArchStep.checked (s : ArchStep w e sig k a c o) (edge : Edge e sig k a c o) (model : PlatformState) :
    CheckedTick w e sig model k a c o :=
  s.elim (fun p => ⟨p.tick model,KeyHandoff.GuardCheck.pid p⟩)
    (fun q => ⟨Schedule.Logged.startTick ⟨q.1.1,q.2⟩ model,
      KeyHandoff.GuardCheck.startup ⟨q.1.1.1,q.2⟩ edge⟩)

end Kernel.Proofs.Direct.RunGuardCold.SysArch
