import Kernel.Proofs.FamilyVmMmapSearchJournal
import Kernel.Proofs.FamilyVmMmapHugePlan

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat brkArea huge_aligned)
open Kernel.Proofs.Direct.UserMap (layoutArea)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost)
open Kernel.Spec.PageTable (hugeBytes hugePageSize)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState}

theorem freeStart {x y : View} {hv : Addr} (r : Started s 19 x u) (a : Arena s x.ram)
    (hb : HugeBackWithFramePointer u hv y) : FixInv s u y.ram := by
  have sl := s.isLt
  refine ⟨(r.arena a).layout.frame (hb.frame.mono fun p h => by unfold layoutArea Window at h; unfold Window; omega),
    hb.frame.mono fun p h => h.1.1,hb.frame.mono fun p h => by unfold brkArea Window at h; unfold Window; omega,
    ⟨hb.procw,hb.wbx,hb.r12,hb.r13,hb.r14,hb.r15,hb.bp,hb.ret⟩⟩

theorem SearchHead.matches {hb : Addr} {q c : Nat} {z : View} {d : PlatformState}
    (h : SearchHead u hb q c z) (mt : Matches z (view d)) : SearchHead u hb q c (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.bx,by rw [mt.regs]; exact h.run,by rw [mt.regs]; exact h.size,
    by rw [mt.regs]; exact h.edge⟩

theorem Tally.matches {hb : Addr} {q c : Nat} {z : View} {d : PlatformState}
    (h : Tally u hb q c z) (mt : Matches z (view d)) : Tally u hb q c (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.bx,by rw [mt.regs]; exact h.run,by rw [mt.regs]; exact h.size,
    by rw [mt.regs]; exact h.edge⟩

def SearchOut (s : Fin 16) (u : View) (z : View) : Prop :=
  (∃ q c, 0 < c ∧ c ≤ q+1 ∧ q < hugePages s ∧
      bump (c * 0x200000) = Direct.UserAlloc.hugeUp u.regs[2] ∧ SearchFound u q z) ∨
    (z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = 0xfffffffffffffff4)

theorem edgeLt (s : Fin 16) {q : Nat} (hq : q + 1 ≤ hugePages s) :
    (cursor2M (q+1)).toNat < (bump (hugeBytes s) + 0x200000000#64).toNat ↔ q + 1 < hugePages s := by
  have hB : hugeBytes s ≤ 32 * 2^30 := Nat.min_le_left _ _
  have al := huge_aligned s
  have bound := hugePages_bound s
  have edge : (bump (hugeBytes s) + 0x200000000#64).toNat = 0x200000000 + hugeBytes s :=
    Direct.UserAlloc.Unmap.edge_nat s
  have hp : hugePages s * 0x200000 = hugeBytes s := by unfold hugePages hugePageSize; omega
  rw [cursor2M_nat (by omega),edge]
  constructor <;> intro h <;> omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
