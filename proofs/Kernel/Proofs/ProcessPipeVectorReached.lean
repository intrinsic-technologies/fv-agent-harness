import Kernel.Proofs.ProcessPipeVectorRetry

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false

abbrev EntryHistory := InitialWorld → PlatformEnv → SignalSchedule →
  PlatformState → Nat → PlatformState → Prop

end Kernel.Proofs.Direct.ProcessPipeVector
