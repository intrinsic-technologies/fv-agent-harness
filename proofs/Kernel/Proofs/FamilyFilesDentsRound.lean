import Kernel.Proofs.FamilyFilesDentsSelect
import Kernel.Proofs.FamilyFilesFstatInspect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {slot : Fin 16} {j i k : Nat} {p q r : Addr}

def DentsPass (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j i k : Nat) (a : PlatformState) : Resume.Post :=
  fun t c => SegEnd w e sig b k a t c ∧ Frame Inputs (view a).ram (view c).ram ∧
    DentsCursor j (i+1) (view c) ∧ (view c).pc = if i = 255 then 0x2044e0 else 0x20449a

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
