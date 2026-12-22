import Kernel.Proofs.ProcessFileRegularState

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
set_option autoImplicit false

structure Occupied (m : Ram) : Prop where
  root : inoId m 0 ≠ 0
  file : ∀ k : Description, (openFile m k).refs ≠ 0 →
    ofKind m k.val = 1 ∨ ofKind m k.val = 2 →
    ∀ u : Inode, (ofObj m k.val).toNat = u.val → inoId m u.val ≠ 0

end Kernel.Proofs.Direct.ProcessFiles.Regular
