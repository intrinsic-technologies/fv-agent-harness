import Kernel.Proofs.RoleLoaderExecInodeARows

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {src info : Addr}

def InodeLoadPost (i : Fin 16) (info : Addr) (x z : View) : Prop :=
  ProcRecovery.Load.BootPost i 0x123fe40 info x z ∨ ProcRecovery.Load.ShortPost i 0x123fe40 info x z

def inodeTruncated (m : Ram) (src : Addr) (n : Nat) : Bool :=
  decide (elfSrcSize m src ≠ KernelObjects.Ramfs.inoSize m n)

def inodeLoadCostAfterValidation (i : Fin 16) (x : View) (n : Nat) (src info : Addr) : Nat :=
  ProcRecovery.Load.inodeLoadCostG i x n (inodeTruncated x.ram src n) info

end Kernel.Proofs.Direct.SlotModel.Selected
