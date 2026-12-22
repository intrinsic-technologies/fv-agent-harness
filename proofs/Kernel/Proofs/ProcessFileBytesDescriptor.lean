import Kernel.Proofs.ProcessFileBytesIntervals
import Kernel.Proofs.ProcessOutWriteNoFile
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessOutside (NoFile)
open ProcessView.Files (Description Inode File)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {x : PlatformState} {s : TraceStates} {i : Slot} {j l : Nat}

theorem excludeRegular (tables : FsRun.RuntimeTables w x.cpu.external)
    (absent : ¬ ∃ o u, File x i x.cpu.GPR[7].toNat o u) :
    NoFile x.cpu.external i x.cpu.GPR[7] := by
  intro d o fd slot kind
  have number := (FsRun.slot_read x.cpu.external i d).symm.trans slot
  have busy := tables.balanced.holds i d o number
  have used : (openFile x.cpu.external o).refs ≠ 0 := by
    rw [FsRecovery.file_refs]
    exact fun eq => busy (UInt32.toNat_inj.mp eq)
  have valid := tables.files.objects o used
  rw [FsRun.file_read] at valid
  change KernelObjects.FdPipe.ValidObject (ofKind x.cpu.external o.val).toNat
    (ofObj x.cpu.external o.val).toNat at valid
  have bound : (ofObj x.cpu.external o.val).toNat < 256 := by
    rcases valid with f | p
    · exact f.2.1
    exact Nat.lt_trans p.2 (by decide)
  have arg : d.val = x.cpu.GPR[7].toNat := by
    rw [fd,bump,addr_nat (by omega)]
  refine absent ⟨o,⟨_,bound⟩,⟨d,arg,number,busy⟩,?_,?_⟩
  · have safe := ofileAddr_bounds o.isLt
    have addr : (ofileAddr o.val + 4).toNat = (ofileAddr o.val).toNat + 4 := addr_sum _ 4 (by omega)
    unfold ofKind at kind
    rw [PrepMap.load32 _ (by omega)] at kind
    exact List.mem_cons.mpr (.inl (UInt32.toBitVec_inj.mp kind))
  have safe := ofileAddr_bounds o.isLt
  have addr : (ofileAddr o.val + 8).toNat = (ofileAddr o.val).toNat + 8 := addr_sum _ 8 (by omega)
  change _ = (memLoad x.cpu.external (ofileAddr o.val + 8) 32).toNat
  rw [PrepMap.load32 _ (by omega)]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem Backward.unselected (old : Backward s j l) (call : Call pin s i j)
    (absent : ¬ ∃ o u, File (s j) i (s j).cpu.GPR[7].toNat o u) :
    Visit s j l := by
  apply old.visit
  intro t p o u pos _ hit
  have eq : p = i := Option.some.inj (hit.entry.2.1.symm.trans call.2.1)
  subst p
  exact absent ⟨o,u,hit.file⟩

end Kernel.Proofs.Direct.ProcessFileBytes
