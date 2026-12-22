import Kernel.Proofs.ProcessFilesRenamePaths
import Kernel.Proofs.ProcessFilesRenameRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles (Fields canMoveParent mode_read owner_read parent_read)
open Paths (callerUid)
open Paths.Remove (deniedMask)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m n r : Ram} {i : Fin 16} {src dst : Path} {u p : Inode} {z : View}

private theorem access (fr : Frame (Window 0x222ae0 0x206800) m n)
    (pass : deniedMask i n p.val &&& 3 = 0) : Can m p (callerUid i n).toNat 3 := by
  have can := (canMoveParent i n p).mp pass
  have own : inoUid m p.val = inoUid n p.val := Fields.table fr p.isLt 20 32 (by decide)
  unfold Can at can ⊢
  rw [(Fields.table fr p.isLt).perm,owner_read,own]
  rw [owner_read] at can
  exact can

private theorem sourceAccess (fr : Frame (Window 0x222ae0 0x206800) m n)
    (data : Out 0x123fee0 0x123fee4 n)
    (index : u.val = (memLoad n 0x123fee4 32).toNat)
    (pass : deniedMask i n (memLoad n 0x123fee0 32).toNat &&& 3 = 0)
    (uniq : ProcessPath.Unique) (siblings : ProcessPath.Siblings m)
    (old : AtPath m src u) : CanMove m (callerUid i n).toNat src := by
  intro v p look up
  have eq := uniq siblings look old
  subst v
  have found : memLoad n 0x123fee4 32 ≠ 0xffffffff := by
    intro miss
    rw [miss] at index
    exact absurd (index ▸ u.isLt : (0xffffffff#32).toNat < 256) (by decide)
  rw [(Fields.table fr u.isLt).parentEq,parent_read,index,data.link found] at up
  rw [up] at pass
  exact access fr pass

theorem Accepted.paths (ok : Accepted i z.ram n)
    (before : Frame (Window 0x222ae0 0x206800) m z.ram)
    (after : Frame (Window 0x222ae0 0x206800) n r)
    (data : Out 0x123fee0 0x123fee4 z.ram)
    (first : ∀ u : Inode, u.val = (memLoad z.ram 0x123fee4 32).toNat → AtPath m src u)
    (second : ProcessPath.Lookup m dst z 0x123fee8 0x123feec 0x629540)
    (uniq : ProcessPath.Unique) (siblings : ProcessPath.Siblings m) :
    CanMove m (callerUid i z.ram).toNat src ∧ CanMove m (callerUid i z.ram).toNat dst ∧
    ∃ u, AtPath m src u ∧ AtPath r dst u ∧ generation m u = generation r u := by
  obtain ⟨lo,hi,_,named,srcPass,dstPass,_,effect⟩ := ok
  let u : Inode := ⟨(memLoad z.ram 0x123fee4 32).toNat,hi⟩
  have old := first u rfl
  obtain ⟨p,name,base,eq,prior,dir,idx,nm⟩ := second.named named
  subst dst
  refine ⟨sourceAccess before data rfl srcPass uniq siblings old,?_,u,old,?_⟩
  · intro v d seen parentEq
    obtain ⟨q,hit,_,_,_,_,up,_⟩ := ProcessPath.childAt seen
    have same := uniq siblings hit prior
    have matchParent := parentEq.symm.trans (up.trans (congrArg Fin.val same))
    rw [← idx,← matchParent] at dstPass
    exact access before dstPass
  have done : AtPath n (base ++ [name]) u ∧ generation m u = generation n u := by
    rcases effect with ⟨same,ram⟩ | ⟨diff,edit⟩
    · have found := second.present u (congrArg BitVec.toNat same)
      rw [ram]
      exact ⟨carryPath before found,(Fields.table before u.isLt).gen⟩
    have ne : (memLoad z.ram 0x123feec 32).toNat ≠ u.val :=
      fun eq => diff (BitVec.eq_of_toNat_eq eq.symm)
    rw [← idx] at edit
    exact CheckedEdit.destination (u := u) edit lo ne before old prior dir nm second.present
  exact ⟨carryPath after done.1,done.2.trans (Fields.table after u.isLt).gen⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
