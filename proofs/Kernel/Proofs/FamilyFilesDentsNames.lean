import Kernel.Proofs.FamilyFilesDentsName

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
    {b : PlatformState} {slot : Fin 16} {j i : Nat} {r m : Ram}
    {rs : Direct.ProcessRun.Regs} {n : BitVec 16}

def DentsNamed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j i : Nat) (r : Ram) (k : Nat) (a : PlatformState) : Resume.Post :=
  fun u c => SegEnd w e sig b k a u c ∧ DentsLine j i r (view c) ∧ (view c).pc = 0x204450

def DentsMore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (j k : Nat) (a : PlatformState) :
    Resume.Post :=
  fun u c => SegEnd w e sig b k a u c ∧ DentsLoop rs m n (j+1) (view c)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
