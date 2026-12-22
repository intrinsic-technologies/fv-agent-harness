import Kernel.Proofs.FamilyFilesDentsBuild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h : PlatformState} {slot : Fin 16} {l : Nat} {n : BitVec 16}

def DentsPacked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (n : BitVec 16) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun u c => SegEnd w e sig b l h u c ∧ DentsBase (view h).regs (view h).ram n (view c).ram ∧
    (view c).pc = 0x20459d ∧ ∃ j, j ≤ 56 ∧ DentsCount j (view c)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
