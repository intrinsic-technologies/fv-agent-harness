import Kernel.Proofs.FsSyscallOpenMode
import Kernel.Proofs.WordCompareAlloc
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FamilyVmMapLoggedStores

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
registry_journal SlotModel.WordCompare.Alloc.scan
registry_journal SlotModel.WordCompare.Alloc.finish
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
leaf_journal SlotModel.WordCompare.Alloc.scan
leaf_journal SlotModel.WordCompare.Alloc.finish
end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.KernelObjects.FdPipe (firstFree procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {p : Fin 16}

abbrev Area (q : Addr) : Prop := Window 0x123fe00 0x120 q

theorem avoidStack (hK : ∀ q, K q → ¬ Area q) (b : Addr) {n : Nat}
    (lo : 0x123fe00 ≤ b.toNat) (hi : b.toNat + n/8 ≤ 0x123ff20) (v : BitVec n) :
    Avoids K (Write.store b v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp k
    exact hK p k (by unfold Area Window; unfold Window at hp; omega)

theorem stackInside {b : Addr} {n : Nat} (lo : 0x123fe00 ≤ b.toNat) (hi : b.toNat + n ≤ 0x123ff20) :
    Inside Workspace b n :=
  ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem allocEntryA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203cd0)
    (sp : x.regs[4] = 0x123fed0)
    (proc : x.regs[14] = Transport.proc KernelLinkMap.pinned p) :
    OtherCert K 10 x (WordCompare.Alloc.Entry p x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip203cd0 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip203cd3 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ WordCompare.Alloc.ip203cd5 rfl unchanged rfl) 0x202120 0x203cda
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]
    exact stackInside (by decide) (by decide)
  · rw [sp]
    exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip202120 rfl unchanged rfl) with [sp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip202121 rfl unchanged rfl) with [sp]
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip202124 rfl unchanged rfl) with [sp]
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip20212b rfl unchanged rfl) with [sp]
  refine AvoidCert.jcc (markOther _ _ WordCompare.Alloc.ip20212e rfl unchanged rfl) 0x202153 0x202130
    (by decide) rfl (by decide) rfl ?_
  simp (config := { decide := true }) only [StatusFlags.ofRFLAGS_store,↓reduceIte]
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip202130 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ WordCompare.Alloc.ip202132 rfl unchanged rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · have ident : x.regs[14] = procAddr p := proc
    simpa using ident
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
