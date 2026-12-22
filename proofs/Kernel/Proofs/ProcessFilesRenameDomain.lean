import Kernel.Proofs.ProcessFilesRenameSiblings
import Kernel.Proofs.ProcessFilesRenameTransition
import Kernel.Proofs.ProcessFileRegularResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun
open SlotModel.FsRun.Rename.Trace (Second OnlyTarget onlyFound)
open SlotModel.SysSeek (ReadByte)
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m n : Ram} {i : Fin 16} {a : PlatformState} {z : View}

private theorem lookupAgreement (post : Second a i z)
    (dir : (view a).regs[1] = 0x123fee8) (ino : (view a).regs[8] = 0x123feec)
    (name : (view a).regs[9] = 0x629540) (buf : (view a).regs[2] = 0x629440) :
    MetaAgree z.ram (view a).ram := by
  apply rowMeta
  intro p hp
  symm
  apply post.linked.frame
  have low : FsRun.Records p := by
    rcases hp with table | offsets
    · exact table.records
    exact ⟨by omega,by omega⟩
  unfold FsRun.Records at low
  unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
  rw [dir,ino,name,buf]
  unfold Window
  simp only [BitVec.reduceToNat]
  omega

private theorem scanTarget (dom : Domain z.ram) (plan : ProcessPath.DomainPlan)
    (post : Second a i z) (ok : z.regs[0] = 0)
    (dir : (view a).regs[1] = 0x123fee8) (ino : (view a).regs[8] = 0x123feec)
    (name : (view a).regs[9] = 0x629540) (buf : (view a).regs[2] = 0x629440)
    (nz : memLoad z.ram 0x629540 8 ≠ 0) :
    ∃ label, ProcessPath.Name z.ram 0x629540 label ∧
      OnlyTarget z.ram (memLoad z.ram 0x123fee8 32).toNat
        (memLoad z.ram 0x123feec 32).toNat label := by
  have agree := lookupAgreement post dir ino name buf
  have scan := post.scan plan
  rcases (post.linked.success ok).1.ino with hi | miss
  · obtain ⟨label,nm,found⟩ := scan.named ok (by rw [name]; exact nz)
    let v : Inode := ⟨_,hi⟩
    have unique := onlyFound dom (found agree v rfl)
    change OnlyTarget z.ram (memLoad z.ram (view a).regs[1] 32).toNat
      (memLoad z.ram (view a).regs[8] 32).toNat label at unique
    rw [dir,ino] at unique
    rw [name] at nm
    exact ⟨label,nm,unique⟩
  obtain ⟨label,nm,absent⟩ := scan.missing ok miss
  have none := absent agree
  rw [dir] at none
  rw [name] at nm
  refine ⟨label,nm,?_⟩
  rintro v ⟨nonroot,live,linked,up,bytes⟩
  exact (none v nonroot live linked up bytes).elim

theorem RenameMutation.domain (run : RenameMutation i m n)
    (plan : ProcessPath.DomainPlan) (old : Domain m) : Domain n := by
  obtain ⟨a,z,r,before,post,ok,dir,ino,name,buf,accepted,after⟩ := run
  have dom := old.frame (before.mono fun _ hp => .inl (.inl hp))
  refine Domain.frame ?_ (after.mono fun _ hp => .inl (.inl hp))
  obtain ⟨lo,hi,_,nz,_,_,_,same | moved⟩ := accepted
  · rw [same.2]
    exact dom
  have hd := (post.linked.success ok).1.dir
  rw [dir] at hd
  obtain ⟨label,nm,only⟩ := scanTarget dom plan post ok dir ino name buf nz
  let u : Inode := ⟨(memLoad z.ram 0x123fee4 32).toNat,hi⟩
  have ne : (memLoad z.ram 0x123feec 32).toNat ≠ u.val :=
    fun eq => moved.1 (BitVec.eq_of_toNat_eq eq.symm)
  exact moved.2.2.domain (u := u) lo ne hd nm only dom

theorem renameDomain (plan : ProcessPath.DomainPlan) : Regular.AtResult Domain RenameAt := by
  intro w e sig b j i n ip t c _ _ out old
  rcases out.transition with keep | edit
  · exact old.frame (keep.mono fun _ hp => .inl (.inl hp))
  exact edit.domain plan old

end Kernel.Proofs.Direct.ProcessFiles
