import Kernel.Proofs.RunServiceRamfsWriteRounds

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs SlotModel.RamfsWrite
set_option autoImplicit false

def resized (r : Ram) (i : Nat) (off : Addr) (k : Nat) : Ram :=
  if k = 0 ∨ off.toNat + k ≤ (inoSize r i).toNat then r
  else memStore r (inodeAddr i + 8) (off + bump k)

inductive Change (m n : Ram) : Prop
  | unchanged (fr : Frame FsRun.Metadata m n)
  | ran {i : Nat} {off len : Addr} {r : Ram} {k cost : Nat}
      (hi : i < 256) (room : off.toNat + len.toNat ≤ 0x800000)
      (fit : k ≤ len.toNat) (path : Rounds i off len m 0 r k cost)
      (fr : Frame FsRun.Metadata (resized r i off k) n)

def Moved (m n : Ram) : Prop :=
  ∃ r, Frame FsRun.Metadata m r ∧ Change r n

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
