import Kernel.Proofs.ScheduleRunParkEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Assembly.Slice (PeerFrame)
open Schedule (ChangeDetail)
open SlotModel (Selected KernelChecked KernelState)
open SlotModel.Schedule (current LoadSite ChangeBytes InstallBytes StartupBytes ScanFrame
  SameSlot PeerChanged stateWord carry_prior slot_different)
open SlotModel.SysTransition (slotNum slotWord)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {k : Nat} {v i : Fin 16} {ret : Addr}

def InstalledEndpoint (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (v : Fin 16) (ret : Addr) : Resume.Post :=
  fun l y => InstalledWaiting w e sig b x v ret l y ∧ ParkEndpoint x y ∧ ∀ t, ParkSlot t x y

end Kernel.Proofs.Direct.RunGuardCold
