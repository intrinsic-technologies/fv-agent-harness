import Kernel.Proofs.ProcessFilesRemoveTransition
import Kernel.Proofs.ProcessFilesRemoveRow
import Kernel.Proofs.ProcessFilesDomainFrame

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths.Remove (Edited Untouched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Domain.remove {m : Ram} {k : Nat} {x : View} {rs : ProcessRun.Regs}
    (old : Domain m) (lo : 4 ≤ k) (hi : k < 256) (edit : Edited rs m k x) :
    Domain x.ram := by
  have rm := Removed.ofEdit edit lo hi
  have root : inoParent m 0 = inoParent x.ram 0 :=
    rm.other 0 (by decide) (by omega) 24 32 (by decide)
  have next : memLoad x.ram 0x4292e0 64 = memLoad m 0x4292e0 64 := by
    apply (removeChange edit lo hi).frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p left right
    have := inodeAddr_bounds hi
    unfold Untouched Window
    simp only [BitVec.reduceToNat] at left right ⊢
    omega
  refine old.transport (root.symm.trans old.links.root) (by rw [next]; exact old.next) ?_
  intro u _ live linked
  have ne : k ≠ u.val := by
    intro eq
    have gone := rm.gone
    rw [eq] at gone
    rcases gone with gone | gone
    · exact live ((generation_read x.ram u).trans gone)
    exact linked (UInt32.toBitVec_inj.mp ((nlink_read x.ram u).trans gone))
  have f := rm.other u.val u.isLt ne
  exact ⟨fun eq => live (f.gen.symm.trans eq),f.dword 28 (by decide),f.parentEq,
    fun _ => ⟨f.name,f.symm.name⟩⟩

theorem removeDomain [Kernel.Proofs.NetworkConfig] : Regular.AtResult Domain RemoveAt := by
  intro w e sig b j i n ip t c _ _ stop old
  rcases stop.transition with fr | ⟨_,_,_,_,before,lo,hi,edit,last⟩
  · exact old.frame (fr.mono fun _ hp => .inl (.inl hp))
  have prior := old.frame (before.mono fun _ hp => .inl (.inl hp))
  exact (prior.remove lo hi edit).frame (last.mono fun _ hp => .inl (.inl hp))

end Kernel.Proofs.Direct.ProcessFiles
