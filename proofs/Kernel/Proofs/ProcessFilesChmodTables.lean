import Kernel.Proofs.ProcessFilesChmodDelta
import Kernel.Proofs.ProcessFilesChmodInstances
import Kernel.Proofs.ProcessFilesChmodPreserved
import Kernel.Proofs.ProcessFileRegularFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRun.FamilyFiles (chmodUpdate chmodFiles)
open ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {i : Nat}

private theorem typeBits (md : BitVec 32) (arg : Addr) :
    ((md &&& 0xf000) ||| (arg.setWidth 32 &&& 0x1ff)) &&& 0xf000 = md &&& 0xf000 := by
  bv_kernel

theorem chmodType (m : Ram) (hi : i < 256) (arg : Addr) (u : Inode) :
    inoMode (chmodUpdate m i arg) u.val &&& 0xf000 = inoMode m u.val &&& 0xf000 := by
  by_cases eq : i = u.val
  · subst i
    unfold inoMode chmodUpdate
    rw [read_back _ _ _ (by decide) (by decide)]
    exact typeBits _ _
  have same : inoMode m u.val = inoMode (chmodUpdate m i arg) u.val :=
    chmodField m hi arg u 16 32 (by decide) (.inl eq)
  rw [same]

theorem chmodTablesUpdate (hi : i < 256) (arg : Addr) (old : Tables m) :
    Tables (chmodUpdate m i arg) := by
  have data := ChmodData.update (m := m) (arg := arg) hi
  have fr := chmodFiles m hi arg
  constructor
  · intro u live
    rw [← data.id u] at live
    unfold Node
    rw [chmodType m hi arg u,← data.len u]
    exact old.nodes u live
  intro k busy u obj
  have key : ofObj (chmodUpdate m i arg) k.val = ofObj m k.val :=
    fr.load (n := 32) ((Registry.ofile_inside k).sub 8 4 (by decide))
  have kind : ofKind (chmodUpdate m i arg) k.val = ofKind m k.val :=
    fr.load (n := 32) ((Registry.ofile_inside k).sub 4 4 (by decide))
  have pos : position (chmodUpdate m i arg) k = position m k :=
    fr.load (n := 64) ((Registry.ofile_inside k).sub 16 8 (by decide))
  rw [(FsRun.file_headers fr).1 k] at busy
  rw [key] at obj
  unfold Row
  rw [kind,chmodType m hi arg u,pos]
  exact old.rows k busy u obj

variable [Kernel.Proofs.NetworkConfig]

theorem chmodTables : ChmodTables := by
  refine chmodPreserved (P := Tables) ?_ ?_
  · intro m n fr old
    exact old.frame fr
  intro m i hi arg old
  exact chmodTablesUpdate hi arg old

end Kernel.Proofs.Direct.ProcessFiles.Regular
