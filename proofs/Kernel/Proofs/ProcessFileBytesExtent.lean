import Kernel.Proofs.ProcessFilesWriteLeafTables
import Kernel.Proofs.ProcessFilesWriteLeafSplice
import Kernel.Proofs.ProcessFilesSeekPhysical

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.DwordCompare.Write (Source LowReturn filePos fileIndex outsideOffset)
open ProcessView.Files (Inode generation size contents)
open ProcessFiles (generation_read size_read metaTable)
open ProcessFiles.WriteLeaf (Blocks Result Splice writtenId lowMetadata payload)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {i : Fin 16} {s ret v : Addr} {x z : View}
    {o : Fin 128} {c : PlatformState}

theorem scalarExtent (src : Source w i s ret x) (blocks : Blocks x.ram)
    (answer : Result w x i s ret o Splice z) (reg : z.regs[0] = v)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view c)) (u : Inode) :
    generation x.ram u = generation c.cpu.external u ∧
    size c.cpu.external u = if u.val = fileIndex x o ∧ 0 < v.toInt then
      max (size x.ram u) ((filePos x.ram o).toNat + v.toNat) else size x.ram u := by
  have last : Frame FsRun.TableBytes z.ram c.cpu.external :=
    mt.direct.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
  have after := metaTable last
  have low (h : LowReturn x i s ret z) (neg : ¬ 0 < z.regs[0].toInt) :
      generation x.ram u = generation c.cpu.external u ∧
      size c.cpu.external u = if u.val = fileIndex x o ∧ 0 < v.toInt then
        max (size x.ram u) ((filePos x.ram o).toNat + v.toNat) else size x.ram u := by
    have fr := (lowMetadata src.area h).trans (last.mono fun _ hp => .inl hp)
    have keep := MetaAgree.of_agreeOn (FsRun.metadata_agreement fr) (by simp [ramfsInvSupport])
    rw [reg] at neg
    rw [ite_eq_right (fun h : u.val = fileIndex x o ∧ 0 < v.toInt => neg h.2),
      generation_read,generation_read,size_read,size_read,keep.id u.isLt,keep.size u.isLt]
    exact ⟨rfl,rfl⟩
  cases answer with
  | denied q => exact low (.stop _ (.inl rfl) q) (by rw [q.ax]; decide)
  | fault bad q => exact low (.fail bad q) (by rw [q.out.ax]; decide)
  | file out _ entry _ report done =>
    have eq := out.out.ax.symm.trans reg
    refine ⟨?_,?_⟩
    · rw [generation_read,generation_read,← after.id u.isLt,writtenId src out]
    have full := metaTable ((done.frame.mono fun _ hp => outsideOffset.tables o hp).trans last)
    have data := report.2.2 blocks u
    dsimp only at data
    rw [eq] at data
    rw [size_read,← full.size u.isLt,← size_read]
    have len := congrArg List.length data
    split
    · rename_i pos
      rw [ite_eq_left pos] at len
      simp only [contents,payload,List.length_append,List.length_take,List.length_replicate,
        List.length_drop,List.length_ofFn] at len
      omega
    · rename_i miss
      rw [ite_eq_right miss] at len
      simpa only [contents,List.length_ofFn] using len

end Kernel.Proofs.Direct.ProcessFileBytes
