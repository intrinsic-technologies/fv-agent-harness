import Kernel.Proofs.AssemblySliceCostRoot
import Kernel.Proofs.AssemblyRoot
import Kernel.Proofs.KeyAfterTrap
import Kernel.Proofs.UserFaultCheckedResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (root Installed TrapSwitchCheck TrapSwitchReturn RootStep
  controlledSwitch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

theorem Context.switched {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
    (h : Context w e b) (ready : Ready w e c) (back : UserRun.TrapBacked c.cpu.external)
    (data : DataKept b c) (cs : c.cpu.CS = kcs) (ss : c.cpu.SS = b.cpu.SS)
    (tables : Frame BootPT.area b.cpu.external c.cpu.external)
    (system : UserState.System c.cpu) : Context w e c := by
  refine ⟨ready,back,cs,ss.symm ▸ h.ss,?_,?_,data.segments h.data,system,
    ready.image h.image tables,h.holes.frame (tables.mono fun _ hp => hp.area),?_⟩
  · rw [ss,h.nonCode]
  · rw [ss,h.flatStack]
  · rw [data.debugctl,h.busOff]

theorem rootStepChecked {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Option (Fin 16)} {base a c : PlatformState} {j : Nat} {o : StepObs}
    (hit : RootStep w e sig i j a c o) : Assembly.Slice.CheckedTick w e sig base j a c o :=
  ⟨(Assembly.RootTick.trap (b := base) hit.1 hit.2).toTick,KeyHandoff.trap_switch hit.1⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
