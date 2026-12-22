import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFilesRenameSource
import Kernel.Proofs.ProcessFilesReadValue

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.RenameLookup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun
open SlotModel.FsRun.Rename (OldCall NewCall Resolved)
open SlotModel.FsRun.Paths (pathScratch)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {rs : Direct.ProcessRun.Regs} {i : Fin 16} {a b : PlatformState}
  {v x y z : View}

private theorem low {p : Addr} (hp : ReadByte p) : FsRun.Records p := by
  rcases hp with table | offsets
  · exact table.records
  exact ⟨by omega,by omega⟩

theorem records (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    Frame ReadByte m n := by
  refine fr.mono fun p hp => ⟨ReadByte.input hp,?_⟩
  have h := low hp
  unfold FsRun.Records at h
  unfold pathScratch Window
  omega

private theorem oldName (new : NewCall i rs y.ram x) (mt : Matches x (view b))
    (post : ProcessPath.Post b i 0x123fe20 0x204b09 z) :
    memLoad z.ram 0x629400 8 = memLoad y.ram 0x629400 8 := by
  have keep : Frame (Window 0x629400 1) y.ram z.ram := by
    refine (new.frame.mono ?_).trans ((mt.mem.mono ?_).trans (post.linked.frame.mono ?_))
    · intro p hp
      unfold Window at *
      omega
    · intro p hp
      unfold Window at hp
      exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
    intro p hp
    unfold Window at hp
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [mt.regs,new.path,new.name,new.dir,new.ino]
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  exact keep.load (n := 8) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

theorem source (first : OldCall i rs m v) (match₁ : Matches v (view a))
    (scan : ProcessPath.DomainPost (view a) y) (ok : y.regs[0] = 0)
    (new : NewCall i rs y.ram x) (match₂ : Matches x (view b))
    (post : ProcessPath.Post b i 0x123fe20 0x204b09 z) (both : Resolved i rs m z)
    (named : memLoad z.ram 0x629400 8 ≠ 0)
    (o : Inode) (idx : o.val = (memLoad z.ram 0x123fee4 32).toNat) :
    inoNlink z.ram o.val ≠ 0 := by
  have agree : MetaAgree z.ram (view a).ram := by
    apply rowMeta
    intro p hp
    refine (match₁.mem p (ReadByte.input hp)).trans
      ((first.frame p ?_).trans ((records both.frame) p hp).symm)
    have h := low hp
    unfold FsRun.Records at h
    unfold Window
    omega
  have nonzero : memLoad y.ram (view a).regs[9] 8 ≠ 0 := by
    rw [match₁.regs,first.name,← oldName (y := y) new match₂ post]
    exact named
  obtain ⟨_,_,found⟩ := scan.named ok nonzero
  have hit := found agree o (by
    rw [match₁.regs,first.ino,← renameOldWord (y := y) new match₂ post]
    exact idx)
  exact fun zero => hit.2.2.1 (UInt32.toBitVec_inj.mp ((nlink_read z.ram o).trans zero))

theorem destination (new : NewCall i rs n x) (mt : Matches x (view b))
    (post : ProcessPath.Post b i 0x123fe20 0x204b09 z) (live : LivePost (view b) z i)
    (ok : z.regs[0] = 0) (named : memLoad z.ram 0x629540 8 ≠ 0) :
    ∃ d : Inode, d.val = (memLoad z.ram 0x123fee8 32).toNat ∧ DirTag z.ram d := by
  have agree : MetaAgree z.ram (view b).ram := by
    apply rowMeta
    intro p hp
    symm
    apply post.linked.frame
    have h := low hp
    unfold FsRun.Records at h
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [mt.regs,new.path,new.name,new.dir,new.ino]
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  obtain ⟨d,idx,tag⟩ := live.directory ok (by rw [mt.regs,new.name]; exact named) agree
  exact ⟨d,by rw [mt.regs,new.dir] at idx; exact idx,tag⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.RenameLookup
