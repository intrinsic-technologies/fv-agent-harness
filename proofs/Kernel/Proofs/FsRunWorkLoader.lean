import Kernel.Proofs.FsRunTables
import Kernel.Proofs.RamfsState
import Kernel.Proofs.RoleLoaderValidateLoad
import X86Proofs.Refine.Lemma.Store

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open X86Proofs.Refine RoleLoader

variable {m n : Ram} {len : Nat} {w : InitialWorld} {r : Role} {x y z u : View}

theorem WorkDir.common (d : WorkDir m)
    (f : Frame (fun p => Common p ∧ ¬ Window 0x222b00 4 p) m n) : WorkDir n := by
  apply d.frame
  apply f.mono
  intro p hp
  unfold Window at hp
  unfold Common Window
  omega

end Kernel.Proofs.Direct.FsRun
