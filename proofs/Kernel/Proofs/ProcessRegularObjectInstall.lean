import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.FsSyscallOpenSuccess

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.FsRun.Open
open SlotModel.DwordCompare.Write (position)
open ProcessView.Files (Description Inode)
set_option autoImplicit false

structure Installed (m n : Ram) (o : Description) (u : Inode) : Prop where
  free : (openFile m o).refs = 0
  refs : (openFile n o).refs = 1
  tag : ofKind n o.val = (Mode.kind (Mode.bits m u.val)).setWidth 32
  object : (ofObj n o.val).toNat = u.val
  offset : position n o = 0
  other : ∀ k : Description, k ≠ o → Frame (Window (0x211d60 + 24*k.val) 24) m n
  mode : ∀ v : Inode, inoMode n v.val = inoMode m v.val
  id : ∀ v : Inode, inoId n v.val = inoId m v.val
  size : ∀ v : Inode, inoSize n v.val = inoSize m v.val ∨ (v = u ∧ inoSize n v.val = 0)

def InstallSuccess : Prop :=
  ∀ {rs : Direct.ProcessRun.Regs} {x : View} {count i : Nat} {p : Fin 16} {d : Fin 32}
    {k : Nat} {z : View} (hi : i < 256), Mode.Success rs x count i p d k z →
    ∃ hk : k < 128, Installed x.ram z.ram ⟨k,hk⟩ ⟨i,hi⟩ ∧
      (Node x.ram ⟨i,hi⟩ →
        Row z.ram ⟨k,hk⟩ ⟨i,hi⟩ ∧ (Tables x.ram → Tables z.ram))

end Kernel.Proofs.Direct.ProcessFiles.Regular
