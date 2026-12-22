import Kernel.Proofs.ProcessFileRegularOccupied

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
set_option autoImplicit false

structure LiveTables (m : Ram) : Prop where
  nodes : ∀ u : Inode, inoId m u.val ≠ 0 → Node m u
  rows : ∀ k : Description, (openFile m k).refs ≠ 0 →
    ∀ u : Inode, (ofObj m k.val).toNat = u.val → inoId m u.val ≠ 0 → Row m k u

variable {m : Ram}

theorem Tables.live (old : Tables m) : LiveTables m :=
  ⟨fun u active => old.nodes u (.inr active),fun k busy u obj _ => old.rows k busy u obj⟩

theorem LiveTables.tables (old : LiveTables m) (occ : Occupied m) : Tables m := by
  constructor
  · intro u live
    apply old.nodes
    rcases live with rfl | present
    · exact occ.root
    exact present
  intro k busy u obj
  constructor
  · intro tag
    exact (old.rows k busy u obj (occ.file k busy (.inl tag) u obj)).1 tag
  intro tag
  exact (old.rows k busy u obj (occ.file k busy (.inr tag) u obj)).2 tag

end Kernel.Proofs.Direct.ProcessFiles.Regular
