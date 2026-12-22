import Kernel.Proofs.ProcessFileRegularLiveEditScan
import Kernel.Proofs.ProcessFileRegularLiveEditBody
import Kernel.Proofs.ProcessFileRegularLiveReleaseInode

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Paths.Remove (Change Room Untouched detached)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem detachStore {m : Ram} {j : Nat} (lo : 4 ≤ j) (hi : j < 256) (old : Parents m)
    (empty : ∀ u : Inode, u ≠ 0 → DirTag m u → inoId m u.val ≠ 0 →
      inoNlink m u.val ≠ 0 → (inoParent m u.val).toNat ≠ j) :
    Parents (detached m j) := by
  let t : Inode := ⟨j,hi⟩
  have nonroot : t ≠ 0 := by
    intro eq
    have : j = 0 := congrArg Fin.val eq
    omega
  have other (u : Inode) (ne : u ≠ t) : Fields m (detached m j) u.val := by
    have := inodeAddr_bounds u.isLt
    have := inodeAddr_apart hi u.isLt (fun eq => ne (Fin.ext eq.symm))
    have room : Room 0x123fef8 := ⟨by decide,by decide⟩
    refine Fields.of_slot u.isLt ((Change.detach m lo hi room).frame.mono ?_)
    intro p hp
    unfold Untouched Window
    unfold Window at hp
    simp only [BitVec.reduceToNat]
    omega
  have bounds := inodeAddr_bounds hi
  have atMode : (inodeAddr j + 16).toNat = (inodeAddr j).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have atParent : (inodeAddr j + 24).toNat = (inodeAddr j).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have atNext : (inodeAddr j + 24 + 4).toNat = (inodeAddr j + 24).toNat + 4 :=
    addr_sum (inodeAddr j + 24) 4 (by omega)
  have rooted : inoParent (detached m j) j = 0 := by
    unfold inoParent detached
    rw [memStore_zero_split, read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact read_back _ _ _ (by decide) (by decide)
  have gone : inoNlink (detached m j) j = 0 := by
    unfold inoNlink detached
    rw [memStore_zero_split, BitVec.add_assoc]
    exact read_back _ _ _ (by decide) (by decide)
  refine detachParents old nonroot empty ?_ ?_
    (fun u ne => (other u ne 24 32 (by decide)).symm)
    (fun u ne => (other u ne).links.symm) rooted gone
  · intro u
    by_cases eq : u = t
    · subst u
      exact read_past m (inodeAddr j + 24) (0#64) (inodeAddr j) 64
        (by unfold Separate; omega)
    exact (other u eq).id.symm
  intro u
  have mode : inoMode (detached m j) u.val = inoMode m u.val := by
    by_cases eq : u = t
    · subst u
      exact read_past m (inodeAddr j + 24) (0#64) (inodeAddr j + 16) 32
        (by unfold Separate; omega)
    exact (other u eq 16 32 (by decide)).symm
  unfold DirTag
  rw [mode]

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ProcessFiles.Regular.Holders (Parents detachStore inodePutParents)
variable {rs : Regs} {m : Ram} {j : Nat} {x : View} {w : InitialWorld}

private theorem Put.runParents (h : Put rs m j x) (lo : 4 ≤ j) (hi : j < 256)
    (old : RuntimeTables w m) (exit : Exit rs m) (prior : Parents (putRam m j)) :
    PhysicalJournal.Cert (putCost m j + 6) x (fun y => PathResult rs m y ∧ Parents y.ram) := by
  have room : Room 0x123fef8 := ⟨by decide,by decide⟩
  have start : Change j 0x123fef8 m x.ram := by
    rw [h.ram]
    exact (Change.detach m lo hi room).trans (Change.call _ j room 0x2048e1)
  have inv := (start.effect.tables old).boot.fs
  have ret : memLoad x.ram 0x123fef8 64 = 0x2048e1 := by
    rw [h.ram,putRam]
    exact word64_at _ _ _
  have code := ReapJournal.Checked.SlotModel.FsRecovery.Inode.ramfs_inode_put_exact
    hi (by decide) inv room.stack (by decide) h.pc h.sp h.arg ret
  have cost : Direct.FsRecovery.Inode.cost x.ram 0x123fef8 x.regs[5] j = putCost m j := by
    rw [h.ram,h.bp]
    rfl
  rw [cost] at code
  refine AvoidCert.bind code (k := 6) ?_
  rintro y ⟨out,ram⟩
  have done := start.trans (Change.put lo hi room out.effects)
  have stride := (out.regs 15 (by decide) (by decide)).trans h.stride
  refine ((done.exit hi exit).success (q := .rmdir) out.pc out.sp stride rfl).weaken ?_
  intro z back
  refine ⟨back.result (by decide) done.effect,?_⟩
  rw [back.ram]
  have effects := out.effects
  rw [h.ram] at effects ram
  exact inodePutParents prior hi room.stack effects ram

theorem selectedRmdir : EditFor .rmdir Parents := by
  intro w i rs m j x h pc lo hi _ old exit prior
  rcases h.noLinkedChild pc exit with ⟨cost,fail⟩ | ⟨empty,cost,ready⟩
  · exact ⟨cost,fail.weaken fun _ ret =>
      ⟨ret.result (by decide) (.inputs (.refl _)),by rw [ret.ram]; exact prior⟩⟩
  have stack : Parents (putRam m j) :=
    (detachStore lo hi prior empty).storeOutside (a := 0x123fef8) 0x2048e1#64
      (by decide) (.inr (by decide))
  refine ⟨cost+(2+(putCost m j + 6)),ready.bind (m := 2+(putCost m j + 6)) ?_⟩
  rintro y ⟨rip,sel⟩
  refine (sel.invokePut rip hi).bind (m := putCost m j + 6) ?_
  exact fun _ called => called.runParents lo hi old exit stack

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders

variable [Kernel.Proofs.NetworkConfig]

theorem rmdirParents (_plan : LivePlan) (answer : AfterAnswer Parents) :
    CallRow Parents (fun nr => nr = 13) :=
  callWithEdit (q := .rmdir) framedParents Parents.replyFrame
    SlotModel.FsRun.Paths.Remove.selectedRmdir answer

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
