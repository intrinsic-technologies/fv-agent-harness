import Kernel.Proofs.ProcessFileRegularLiveRenameHeader
import Kernel.Proofs.ProcessFileRegularLiveEditDetach
import Kernel.Proofs.ProcessFileRegularLiveReleaseInode

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Rename (parentRam)
open SlotModel.FsRun.Rename.Trace (NameStores Released Unchanged changeOther)
open SlotModel.FsRun.Paths.Remove (detached)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem renameUnchanged {m n : Ram} (old : Parents m) (step : Unchanged m n) :
    Parents n := by
  apply old.inodeFrame
  intro u
  have := inodeAddr_bounds u.isLt
  exact step.table.mono fun _ hp => by unfold Window at hp ⊢; omega

private theorem releaseParents {m a : Ram} {t : Inode}
    (old : Parents m) (release : Released m t.val a)
    (empty : ∀ u : Inode, DirTag m u → (inoParent m u.val).toNat ≠ t.val) :
    Parents a := by
  obtain ⟨lo,_,r,fr,_,effect,out⟩ := release
  have nz : t ≠ 0 := fun h => by rw [h] at lo; exact absurd lo (by decide)
  have prior := renameUnchanged old fr
  have update : RenameHeader.Written r (detached r t.val) t 8 :=
    RenameHeader.written r t (0#64) (by decide)
  obtain ⟨rooted,gone⟩ := RenameHeader.reset r t
  have removed : Parents (detached r t.val) := by
    refine detachParents prior nz ?_ update.ids update.tags update.up
      (fun u ne => update.links u (.inl ne)) rooted gone
    intro u _ tag _ _
    have f := Fields.table fr.table u.isLt
    have mode : inoMode m u.val = inoMode r u.val := f 16 32 (by decide)
    have up : inoParent m u.val = inoParent r u.val := f 24 32 (by decide)
    rw [← up]
    exact empty u (by unfold DirTag; rw [mode]; exact tag)
  have pushed := removed.storeOutside (a := 0x123fed8) (0x204cd7#64)
    (by decide) (.inr (by decide))
  exact inodePutParents pushed t.isLt ⟨by decide,by decide⟩ effect out

theorem renameTarget {m a : Ram} {o t d : Inode}
    (old : Parents m) (release : Released m t.val a) (apart : t ≠ o)
    (located : (inoParent m t.val).toNat = d.val)
    (dest : DirTag m d) (linked : inoNlink m d.val ≠ 0)
    (source : inoNlink m o.val ≠ 0)
    (empty : DirTag m t → ∀ u : Inode, DirTag m u →
      (inoParent m u.val).toNat ≠ t.val) :
    Parents a ∧ t ≠ d ∧ LiveDir a d ∧ inoNlink a d.val ≠ 0 ∧
    inoNlink a o.val ≠ 0 ∧
    (DirTag m t → inoId a t.val = 0 ∨
      (inoId a t.val = inoId m t.val ∧ LiveDir a t ∧
       inoNlink a t.val = 0 ∧ inoParent a t.val = 0)) := by
  have clear : ∀ u : Inode, DirTag m u → (inoParent m u.val).toNat ≠ t.val := by
    intro u tag eq
    obtain ⟨p,up,live,_⟩ := old.up u tag
    have same : p = t := Fin.ext (up.symm.trans eq)
    exact empty (same ▸ live.2) u tag eq
  have diff : t ≠ d := by
    intro same
    subst d
    exact clear t dest located
  have after := releaseParents old release clear
  have other (u : Inode) (ne : t ≠ u) : Fields m a u.val := by
    obtain ⟨_,_,r,fr,change,_⟩ := release
    have f := Fields.table fr.table u.isLt
    have g := changeOther change t.isLt u.isLt (fun h => ne (Fin.ext h))
    exact fun c w fit => (f c w fit).trans (g c w fit)
  have df := other d diff
  have dt : DirTag a d := by
    have mode : inoMode m d.val = inoMode a d.val := df 16 32 (by decide)
    unfold DirTag
    rw [← mode]
    exact dest
  refine ⟨after,diff,⟨after.active d dt,dt⟩,fun eq => linked (df.links.trans eq),
    fun eq => source ((other o apart).links.trans eq),?_⟩
  intro dir
  by_cases live : inoId a t.val = 0
  · exact .inl live
  have mode : inoMode m t.val = inoMode a t.val :=
    release.payload t.val t.isLt live 16 32 (by decide)
  have tag : DirTag a t := by unfold DirTag; rw [← mode]; exact dir
  have gone := release.gone live
  exact .inr ⟨(release.payload.id t.isLt live).symm,⟨live,tag⟩,gone,after.detached t tag gone⟩

theorem renameMove {a n : Ram} {o d : Inode}
    (old : Parents a) (ordinary : 4 ≤ o.val)
    (source : inoNlink a o.val ≠ 0) (dest : LiveDir a d)
    (linked : inoNlink a d.val ≠ 0)
    (stores : NameStores o.val (parentRam a o.val d.val) 0 n) :
    Parents n ∧ (inoParent n o.val).toNat = d.val ∧
    LiveDir n d ∧ inoNlink n d.val ≠ 0 ∧ inoNlink n o.val ≠ 0 := by
  obtain ⟨w,moved⟩ := RenameHeader.moved (o := o) (d := d) stores
  have live (u : Inode) (h : LiveDir a u) : LiveDir n u :=
    ⟨fun eq => h.1 ((w.ids u).symm.trans eq),(w.tags u).mpr h.2⟩
  have links (u : Inode) : inoNlink n u.val = inoNlink a u.val :=
    w.links u (.inr (by decide))
  have keep (u : Inode) (h : inoNlink a u.val ≠ 0) : inoNlink n u.val ≠ 0 :=
    fun eq => h ((links u).symm.trans eq)
  have root : (0 : Inode) ≠ o := fun eq => by rw [← eq] at ordinary; exact absurd ordinary (by decide)
  refine ⟨⟨live 0 old.root,keep 0 old.linked,(w.up 0 root).trans old.self,?_,?_,?_⟩,
    moved,live d dest,keep d linked,keep o source⟩
  · intro u tag
    exact fun eq => old.active u ((w.tags u).mp tag) ((w.ids u).symm.trans eq)
  · intro u tag
    by_cases same : u = o
    · subst u
      exact ⟨d,moved,live d dest,keep d linked⟩
    obtain ⟨p,up,h,k⟩ := old.up u ((w.tags u).mp tag)
    rw [w.up u same]
    exact ⟨p,up,live p h,keep p k⟩
  intro u tag zero
  have ne : u ≠ o := by
    intro eq
    subst u
    exact keep o source zero
  exact (w.up u ne).trans (old.detached u ((w.tags u).mp tag) ((links u).symm.trans zero))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
