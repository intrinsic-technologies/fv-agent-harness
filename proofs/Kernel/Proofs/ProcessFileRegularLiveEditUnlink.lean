import Kernel.Proofs.ProcessFileRegularLiveEditBody
import Kernel.Proofs.ProcessFileRegularLiveFrameStores
import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFilesRemoveDelta

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Open.Rollback (unlinked links)
open SlotModel.FsRun.Paths.Remove (Kind EditFor Edited)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

private theorem afterUnlink {m : Ram} {j : Nat} {rs : ProcessRun.Regs} {x : View}
    (old : Parents m) (lo : 4 ≤ j) (hi : j < 256) (kind : Kind.unlink.wrong m j ≠ true)
    (edit : Edited rs m j x) : Parents x.ram := by
  have before : inoMode m j &&& 0xf000 ≠ 0x4000 := by
    intro eq
    apply kind
    change ((0xf000 &&& inoMode m j) == 0x4000) = true
    rw [BitVec.and_comm,eq]
    decide
  have after : inoMode x.ram j &&& 0xf000 ≠ 0x4000 := by
    rcases edit.2.2 with kept | ⟨z,_,_,_,clear⟩
    · have := inodeAddr_bounds hi
      have link := links hi
      have md : (inodeAddr j + 16).toNat = (inodeAddr j).toNat + 16 :=
        fieldAddr_toNat hi (c := 16) (by decide)
      have same : inoMode (unlinked m j) j = inoMode m j :=
        read_past m (inodeAddr j + 28) (0#32) (inodeAddr j + 16) 32
          (by unfold Separate; omega)
      rw [kept,same]
      exact before
    rw [clear,clearType z hi]
    decide
  have other := (Removed.ofEdit edit lo hi).other
  have keep (u : Inode) (tag : DirTag m u) : Fields m x.ram u.val := by
    apply other u.val u.isLt
    intro eq
    subst j
    exact before tag
  refine old.same ?_ (fun u tag => (keep u tag).id)
    (fun u tag => keep u tag 24 32 (by decide)) (fun u tag => (keep u tag).links)
  intro u
  unfold DirTag
  by_cases eq : j = u.val
  · subst j
    exact iff_of_false before after
  have mode : inoMode m u.val = inoMode x.ram u.val :=
    other u.val u.isLt eq 16 32 (by decide)
  rw [mode]

private theorem selectedUnlink : EditFor .unlink Parents := by
  intro w i rs m j x sel pc lo hi kind tables exit old
  obtain ⟨cost,cert⟩ := sel.unlinkExact pc lo hi tables exit
  exact ⟨cost,cert.weaken fun _ hit =>
    ⟨hit.1.result,afterUnlink old lo hi kind hit⟩⟩

theorem unlinkParents [Kernel.Proofs.NetworkConfig] (answer : AfterAnswer Parents) :
    CallRow Parents (fun nr => nr = 14) :=
  callWithEdit (q := .unlink) framedParents Parents.replyFrame selectedUnlink answer

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
