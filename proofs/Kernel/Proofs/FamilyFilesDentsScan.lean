import Kernel.Proofs.FamilyFilesDentsRound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {slot : Fin 16} {j : Nat}

def DentsScanned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j k : Nat) (a : PlatformState) : Resume.Post :=
  fun t c => SegEnd w e sig b k a t c ∧ Frame Inputs (view a).ram (view c).ram ∧
    DentsCursor j 256 (view c) ∧ (view c).pc = 0x2044e0

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
