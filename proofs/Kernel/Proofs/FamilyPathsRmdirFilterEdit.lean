import Kernel.Proofs.FamilyPathsRemovePut
import Kernel.Proofs.FamilyPathsRemoveFilterEffect

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat} {w : InitialWorld}

theorem Put.runF (h : Put rs m j x) (lo : 4 ≤ j) (hi : j < 256)
    (old : RuntimeTables w m) (exit : Exit rs m) :
    PhysicalJournal.Cert (putCost m j + 6) x (PathResultF rs m) := by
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
  rintro y ⟨out,_⟩
  have done := start.trans (Change.put lo hi room out.effects)
  have stride := (out.regs 15 (by decide) (by decide)).trans h.stride
  refine ((done.exit hi exit).success (q := .rmdir) out.pc out.sp stride rfl).weaken ?_
  exact fun _ ret => ret.resultF (by decide) (done.effectF hi room)

theorem Selected.rmdirF (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) :
    ∃ cost, PhysicalJournal.Cert cost x (PathResultF rs m) := by
  rcases h.empty pc exit with ⟨cost,fail⟩ | ⟨cost,ready⟩
  · exact ⟨cost,fail.weaken fun _ ret => ret.resultF (by decide) (.inputs (.refl _))⟩
  refine ⟨cost+(2+(putCost m j + 6)),ready.bind (m := 2+(putCost m j + 6)) ?_⟩
  rintro y ⟨rip,sel⟩
  refine (sel.invokePut rip hi).bind (m := putCost m j + 6) ?_
  exact fun _ called => called.runF lo hi old exit

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
