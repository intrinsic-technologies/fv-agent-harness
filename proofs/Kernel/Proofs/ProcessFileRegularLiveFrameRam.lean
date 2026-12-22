import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFilesDomainFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram}

theorem Parents.retain (old : Parents m)
    (before : ∀ u : Inode, DirTag n u → DirTag m u)
    (keep : ∀ u : Inode, DirTag m u → inoNlink m u.val ≠ 0 → DirTag n u)
    (ids : ∀ u : Inode, DirTag n u → inoId m u.val = inoId n u.val)
    (up : ∀ u : Inode, DirTag n u → inoParent m u.val = inoParent n u.val)
    (links : ∀ u : Inode, DirTag n u → inoNlink m u.val = inoNlink n u.val) :
    Parents n := by
  have active (u : Inode) (h : DirTag n u) : inoId n u.val ≠ 0 :=
    fun zero => old.active u (before u h) ((ids u h).trans zero)
  have root := keep 0 old.root.2 old.linked
  refine ⟨⟨active 0 root,root⟩,fun z => old.linked ((links 0 root).trans z),
    (up 0 root).symm.trans old.self,active,?_,?_⟩
  · intro u tag
    obtain ⟨p,eq,dir,busy⟩ := old.up u (before u tag)
    have live := keep p dir.2 busy
    refine ⟨p,?_,⟨active p live,live⟩,fun z => busy ((links p live).trans z)⟩
    rw [← up u tag]
    exact eq
  intro u tag zero
  exact (up u tag).symm.trans (old.detached u (before u tag) ((links u tag).trans zero))

theorem Parents.same (old : Parents m)
    (tag : ∀ u : Inode, DirTag m u ↔ DirTag n u)
    (ids : ∀ u : Inode, DirTag m u → inoId m u.val = inoId n u.val)
    (up : ∀ u : Inode, DirTag m u → inoParent m u.val = inoParent n u.val)
    (links : ∀ u : Inode, DirTag m u → inoNlink m u.val = inoNlink n u.val) :
    Parents n :=
  old.retain (fun u => (tag u).mpr) (fun u h _ => (tag u).mp h)
    (fun u h => ids u ((tag u).mpr h)) (fun u h => up u ((tag u).mpr h))
    (fun u h => links u ((tag u).mpr h))

theorem Parents.agree (old : Parents m) (eq : MetaAgree m n) : Parents n := by
  refine old.same ?_ (fun u _ => eq.id u.isLt) (fun u _ => eq.parent u.isLt)
    (fun u _ => eq.nlink u.isLt)
  intro u
  unfold DirTag
  rw [eq.mode u.isLt]

theorem Parents.metadata (old : Parents m) (fr : Frame FsRun.Metadata m n) : Parents n :=
  old.agree (MetaAgree.of_agreeOn (FsRun.metadata_agreement fr) (by simp [ramfsInvSupport]))

theorem Parents.inodeFrame (old : Parents m)
    (fr : ∀ u : Inode, Frame (Window (inodeAddr u.val).toNat 32) m n) :
    Parents n := by
  have area (u : Inode) : Inside (Window (inodeAddr u.val).toNat 32) (inodeAddr u.val) 32 := by
    have := inodeAddr_bounds u.isLt
    exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  refine old.same ?_ ?_ (fun u _ => ((fr u).load (n := 32) ((area u).sub 24 4 (by decide))).symm)
    (fun u _ => ((fr u).load (n := 32) ((area u).sub 28 4 (by decide))).symm)
  · intro u
    have eq : inoMode n u.val = inoMode m u.val :=
      (fr u).load (n := 32) ((area u).sub 16 4 (by decide))
    unfold DirTag
    rw [eq]
  intro u _
  have eq := (fr u).load (n := 64) ((area u).sub 0 8 (by decide))
  rw [BitVec.add_zero] at eq
  exact eq.symm

theorem framedParents : Framed Parents :=
  fun fr old => old.metadata (fr.mono fun _ hp => FsRun.TableBytes.records (.inl hp))

theorem Parents.actual {x y : View} (old : Parents x.ram) (vm : Matches x y) : Parents y.ram :=
  framedParents (vm.mem.mono fun _ hp => FsRun.Records.input hp) old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
