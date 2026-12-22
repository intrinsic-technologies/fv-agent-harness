import Kernel.Proofs.FamilyFilesStatStages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd EndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a c d : PlatformState} {k l t u : Nat} {i : Fin 16} {z : View}

def StatEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock

structure StatBuffer (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (a : PlatformState)
    (h : PlatformState) (t : Nat) (c : PlatformState) : Prop where
  run : SegEnd w e sig b k a t c
  ctx : CopyContext w e i c
  mem : restricted w c.cpu.external
  buffer : StatCopy (view h).regs (view a).ram (view c)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
