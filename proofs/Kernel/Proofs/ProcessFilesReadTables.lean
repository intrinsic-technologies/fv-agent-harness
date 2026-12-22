import Kernel.Proofs.ProcessFilesReadMotion
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFileRegularOccupied

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Checked.Execution
open SlotModel.SysRead (fresh_stack)
open SlotModel.SysSeek (ReadByte)
open ProcessView.Files (Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram}

theorem ReadMotion.agree (h : ReadMotion m n) : MetaAgree m n :=
  MetaAgree.of_agreeOn (FsRun.metadata_agreement h.keep) (by simp [ramfsInvSupport])

theorem ReadMotion.kind (h : ReadMotion m n) (k : Description) :
    ofKind n k.val = ofKind m k.val := by
  apply BitVec.eq_of_toNat_eq
  rw [← Registry.file_kind,← Registry.file_kind,h.headers]

theorem ReadMotion.obj (h : ReadMotion m n) (k : Description) :
    (ofObj n k.val).toNat = (ofObj m k.val).toNat := by
  rw [← Registry.file_obj,← Registry.file_obj,h.headers]

theorem ReadMotion.tables (h : ReadMotion m n) (fs : RamfsInv FsRun.poolWords m)
    (old : Tables m) : Tables n := by
  constructor
  · intro u live
    rw [← h.agree.id u.isLt] at live
    unfold Node
    rw [← h.agree.mode u.isLt,← h.agree.size u.isLt]
    exact old.nodes u live
  intro k busy u obj
  rw [h.headers] at busy
  rw [h.obj] at obj
  have prior := old.rows k busy u obj
  unfold Row
  rw [h.kind,← h.agree.mode u.isLt]
  refine ⟨fun tag => ⟨(prior.1 tag).1,?_⟩,prior.2⟩
  rcases h.positions k u obj with same | bounded
  · rw [same]
    exact (prior.1 tag).2
  exact Nat.lt_of_le_of_lt (Nat.le_trans bounded (fs.size u.val u.isLt)) (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem readTables : AtResult Tables ReadAt := by
  intro w e sig b j i n ip t c ent _ ans old
  obtain ⟨_,_,_,_,arr,_,_,_,_,_,_,_,_,post,mt,_⟩ := ans
  have pre := arr.records
  have initial := ent.src.resources.tables.boot.fs
  have fs := RamfsInv.of_agreeOn
    (FsRun.metadata_agreement (pre.mono fun _ hp => .inl (.inl hp))) initial
  have out := (readMotion fresh_stack post).tables fs (old.frame pre)
  exact out.frame (mt.direct.mem.mono fun _ hp => ReadByte.input hp)

end Kernel.Proofs.Direct.ProcessFiles.Regular
