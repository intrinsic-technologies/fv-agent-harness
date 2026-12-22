import Kernel.Proofs.UserFaultCheckedSwitch
import Kernel.Proofs.PrepCleanupSwitch
import Kernel.Proofs.ScheduleRunStartupInstall
import Kernel.Proofs.ScheduleRunLogPublish
import Kernel.Proofs.AssemblySliceFaultLoad
import Kernel.Proofs.AssemblySliceFaultPeer
import Kernel.Proofs.UserFaultCheckedFx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite LoadTarget InstallBytes Locals
  RootCall root_call_view owner_root_call_logged)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c : PlatformState} {k : Nat} {v : Fin 16} {fs : Addr}

structure SurvivorCall (w : InitialWorld) (e : PlatformEnv) (v : Fin 16)
    (b c : PlatformState) : Prop where
  ctx : Context w e c
  pc : c.cpu.RIP = 0x2074ec
  sp : c.cpu.GPR[4] = 0x123ff18
  src : c.cpu.GPR[7] = c6iMetalLayout.slotPml4 v
  saved : Locals v c.cpu.GPR
  word : memLoad c.cpu.external 0x123ff18 64 = 0x201fad
  owned : Schedule.owner c.cpu.external = (slotNum v).setWidth 32
  kept : Kept b c
  frame : Frame InstallBytes b.cpu.external c.cpu.external

structure SurvivorRooted (w : InitialWorld) (e : PlatformEnv) (v : Fin 16)
    (b c : PlatformState) : Prop where
  ctx : Context w e c
  pc : c.cpu.RIP = 0x201fad
  sp : c.cpu.GPR[4] = 0x123ff20
  saved : Locals v c.cpu.GPR
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 v
  owned : Schedule.owner c.cpu.external = (slotNum v).setWidth 32
  frame : Frame InstallBytes b.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem rootCall_tables {x y : View}
    (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x20d1f8 4 p ∧ ¬ Window 0x123ff18 8 p) x.ram y.ram) :
    Frame BootPT.area x.ram y.ram :=
  fr.mono fun p hp => ⟨Direct.Inputs.tables hp,by unfold BootPT.area at hp; unfold Window; omega,
    by unfold BootPT.area at hp; unfold Window; omega⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
