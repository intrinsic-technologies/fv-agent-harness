import Kernel.Proofs.ScheduleRunSites
import Kernel.Proofs.Loop
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev procAddr (i : Fin 16) := Transport.proc KernelLinkMap.pinned i
def procTF (i : Fin 16) := procAddr i + 0x200
def stackTF : Addr := 0x123ff50
def cell (a : Addr) (j : Nat) : Addr := a + BitVec.ofNat 64 (8*j)

theorem procTF_nat (i : Fin 16) : (procTF i).toNat = 0x20d410 + 912*i.val := by
  change (BitVec.ofNat 64 (0x20d210 + 912*i.val) + BitVec.ofNat 64 512).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem procTF_inside (i : Fin 16) : Inside Workspace (procTF i) 176 := by
  unfold Inside
  rw [procTF_nat]
  refine ⟨by omega,by omega,fun p lo hi => .inl ?_⟩
  omega

theorem stackTF_inside : Inside Inputs stackTF 176 := by
  refine ⟨by decide,by decide,fun p lo hi => .inr (.inl (.inr ?_))⟩
  exact ⟨Nat.le_trans (by decide) lo,hi⟩

def OutsideTF (a : Addr) (p : Addr) := ¬ Window a.toNat 176 p

structure Copied (src dst : Addr) (m : Ram) (k : Nat) (n : Ram) : Prop where
  words : ∀ j, j < k → WordAt n (cell dst j) (memLoad m (cell src j) 64)
  frame : Frame (OutsideTF dst) m n

variable {src dst : Addr} {m n : Ram} {k : Nat}

theorem Copied.empty (src dst : Addr) (m : Ram) : Copied src dst m 0 m :=
  ⟨fun _ hj => by omega,Frame.refl _⟩

theorem Copied.step (h : Copied src dst m k n) (hk : k < 22)
    (sep : Separate src 176 dst 176) (low : 0x100000 ≤ src.toNat)
    (high : src.toNat + 176 ≤ 2^30) :
    Copied src dst m (k+1) (memStore n (cell dst k) (memLoad n (cell src k) 64)) := by
  obtain ⟨_,bound,disjoint⟩ := sep
  have ak : (cell dst k).toNat = dst.toNat + 8*k := addr_sum _ _ (by omega)
  have sk : (cell src k).toNat = src.toNat + 8*k := addr_sum _ _ (by omega)
  have read : memLoad n (cell src k) 64 = memLoad m (cell src k) 64 := by
    apply h.frame.load
    unfold Inside OutsideTF Window
    exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
  rw [read]
  refine ⟨?_,Frame.afterWrite _ _ _ h.frame (by omega) ?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have aj : (cell dst j).toNat = dst.toNat + 8*j := addr_sum _ _ (by omega)
      exact (h.words _ lt).past _ _ (by unfold Separate; omega)
  · intro p out lo hi
    exact out (by unfold Window; omega)

end Kernel.Proofs.Direct.Schedule
