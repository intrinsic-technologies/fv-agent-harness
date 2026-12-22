import Kernel.Proofs.ProcessFileRegularLiveRenameLookup
import Kernel.Proofs.ProcessFileRegularLiveRenamePlan
import Kernel.Proofs.ProcessFileRegularLiveRenameTarget
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessFileRegularScalar

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Rename (Out)
open SlotModel.FsRun.Rename.Trace (ScannedEdit)
open SlotModel.FsRun.Paths.Remove (Kind)
open SlotModel.SysSeek (ReadByte)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

private theorem editedParents {m n : Ram} {o d : Inode}
    (old : Parents m) (ordinary : 4 ≤ o.val) (source : inoNlink m o.val ≠ 0)
    (dest : DirTag m d) (linked : inoNlink m d.val ≠ 0)
    (idx : d.val = (memLoad m 0x123fee8 32).toNat) (out : Out 0x123fee8 0x123feec m)
    (apart : (memLoad m 0x123feec 32).toNat ≠ o.val)
    (edit : ScannedEdit m o.val (memLoad m 0x123feec 32).toNat d.val n) :
    Parents n := by
  obtain ⟨a,prep,stores⟩ := edit
  rcases prep with ⟨_,rfl⟩ | ⟨release,probed⟩
  · exact (renameMove old ordinary source ⟨old.active d dest,dest⟩ linked stores).1
  let t : Inode := ⟨(memLoad m 0x123feec 32).toNat,release.2.1⟩
  have lo : 4 ≤ t.val := release.1
  have nz : t ≠ 0 := fun h => by rw [h] at lo; exact absurd lo (by decide)
  have present : memLoad m 0x123feec 32 ≠ 0xffffffff := by
    intro missing
    have hi := release.2.1
    rw [missing] at hi
    exact absurd hi (by decide)
  have located : (inoParent m t.val).toNat = d.val :=
    (congrArg BitVec.toNat (out.link present)).trans idx.symm
  have empty (dir : DirTag m t) : ∀ u : Inode, DirTag m u →
      (inoParent m u.val).toNat ≠ t.val := by
    have kind : Kind.wrong .rmdir m t.val ≠ true := by
      have tag : 0xf000 &&& inoMode m t.val = 0x4000 := by rw [BitVec.and_comm]; exact dir
      simp [Kind.wrong]
      exact tag
    apply renameEmpty old nz
    intro u nonzero
    have ne : u.val ≠ 0 := fun eq => nonzero (Fin.ext eq)
    exact probed kind u.val (by omega) u.isLt
  obtain ⟨prior,_,live,kept,src,_⟩ :=
    renameTarget (t := t) (o := o) (d := d) old release (fun e => apart (congrArg Fin.val e))
      located dest linked source empty
  exact (renameMove prior ordinary src live kept stores).1

variable [Kernel.Proofs.NetworkConfig]

theorem renameAtParents :
    AtResult Parents Kernel.Proofs.RenameParents.Kernel.Proofs.Direct.ProcessFiles.RenameAt := by
  intro w e sig b j i n ip t c _ _ out old
  obtain ⟨_,_,_,_,_,arr,_,_,_,_,_,first,mt,y,q,_,domain,old1,rel,result⟩ := out
  have prior := old.read arr.records
  have after : Frame ReadByte q.ram c.cpu.external :=
    rel.mem.mono fun _ hp => ReadByte.input hp
  refine readParents after ?_
  rcases result with failed | ⟨ok,_,_,z,new,mt₂,post,live,both,ret⟩
  · rcases failed.2 with err | success
    · exact renameUnchanged (prior.read (RenameLookup.records old1.frame)) err.2
    exact success.2.elim
  have before := prior.read (RenameLookup.records both.frame)
  rcases ret.2 with err | ⟨_,ok₂,accepted⟩
  · exact renameUnchanged before err.2
  obtain ⟨lo,hi,named,named₂,_,_,linked,same | moved⟩ := accepted
  · rw [same.2]
    exact before
  let o : Inode := ⟨(memLoad z.ram 0x123fee4 32).toNat,hi⟩
  have source := RenameLookup.source first mt domain ok new mt₂ post both named o rfl
  obtain ⟨d,idx,tag⟩ := RenameLookup.destination new mt₂ post live ok₂ named₂
  have apart : (memLoad z.ram 0x123feec 32).toNat ≠ o.val :=
    fun eq => moved.1 (BitVec.eq_of_toNat_eq eq.symm)
  have edit := moved.2.2
  rw [← idx] at linked edit
  exact editedParents (o := o) (d := d) before lo source tag linked idx (both.success ok₂) apart edit

theorem renameParents (plan : LivePlan) (answer : AfterAnswer Parents) :
    CallRow Parents (fun nr => nr = 15) :=
  Kernel.Proofs.RenameParents.Kernel.Proofs.Direct.ProcessFiles.renameRow plan
    (denied Parents.replyFrame answer) (scalar Parents.replyFrame answer) renameAtParents

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
