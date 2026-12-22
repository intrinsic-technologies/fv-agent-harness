import Kernel.Proofs.FamilyFilesFdContext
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
    {b h c : PlatformState} {l k : Nat} {i : Fin 16}

abbrev fstatNumber (h : PlatformState) (i : Fin 16) :=
  Fcntl.file (view h).ram i (view h).regs[6]

theorem FdContext.fill (fd : FdContext w e i h) (pc : (view h).pc = 0x202c00) :
    Framed.Proof 26 (view h) (FstatFill (view h).regs (view h).ram (fstatNumber h i)) := by
  apply AvoidCert.atPc pc
  apply AvoidCert.bind (k := 5)
    (fstatFound (view h).regs (view h).flags (view h).ram i fd.proc fd.sp fd.small fd.slot)
  exact fun _ found => found.call

def FstatTested (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t d => SegEnd w e sig b l h t d ∧
    FstatKind (view h).regs (view h).ram (fstatNumber h i) (view d)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
