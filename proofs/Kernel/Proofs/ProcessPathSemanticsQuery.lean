import Kernel.Proofs.ProcessPathSemanticsNormalize

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false

def start (x y : View) (i : Fin 16) :=
  startAt x.ram i (memLoad y.ram x.regs[2] 8)

structure Query (x y : View) (i : Fin 16) (j : Nat) (m : Ram) (raw : List UInt8)
    (path : Path) : Prop where
  links : Links m
  agree : MetaAgree m x.ram
  data : Raw y.ram x.regs[2] raw
  len : raw.length = j
  initial : ∃ (base : Path) (u : Inode), AtPath m base u ∧ u.val = (start x y i).toNat ∧
    path = normalized base raw

end Kernel.Proofs.Direct.ProcessPath
