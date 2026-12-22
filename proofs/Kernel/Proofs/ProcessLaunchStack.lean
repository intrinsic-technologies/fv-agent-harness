import Kernel.Proofs.ProcRecoveryLoadStackKept
import Kernel.Proofs.ProcessLaunchWindow

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Guarantees
open UserMap RoleLoader ProcRecovery.Load
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m t : Ram} {i : Fin 16} {va : Addr} {elf : ByteArray}

def SegmentPage (elf : ByteArray) (j : Nat) : Prop :=
  ∃ n < elfPhCount elf, ∃ v, ProcessView.covers (parsePhdr elf n) v ∧
    (v - USER_VA_BASE) / 4096 = j

theorem untouched (kept : StackKept i m t) (sm : Small va)
    (out : ¬ (0x3ef0 ≤ (va.toNat - USER_VA_BASE)/4096 ∧
      (va.toNat - USER_VA_BASE)/4096 < 0x3ff0))
    (old : WordAt m (pte i va) 0) : WordAt t (pte i va) 0 := by
  have area := sm.pte_area i
  have pos := sm.pte_nat i
  have range : Inside (outsideStackLeaves i) (pte i va) 8 := by
    refine ⟨area.1,area.2.1,?_⟩
    intro p lo hi
    unfold USER_VA_BASE at out
    unfold Small at sm
    unfold outsideStackLeaves Window
    omega
  exact old.frame kept.other range.byte

theorem afterStack (kept : StackKept i m t) (pages : StackPages i 256 t)
    (segments : ∀ v, Small v →
      (Mapped m i v ↔ SegmentPage elf ((v.toNat - USER_VA_BASE)/4096)))
    (tree : UserState.Tree m i) : ExactPages t i elf := by
  intro v sm
  by_cases stk : 0x3ef0 ≤ (v.toNat - USER_VA_BASE)/4096 ∧
      (v.toNat - USER_VA_BASE)/4096 < 0x3ff0
  · refine ⟨fun _ => .inl stk, fun _ => ?_⟩
    let k := (v.toNat - USER_VA_BASE)/4096 - 0x3ef0
    have bound : k < 256 := by unfold k; omega
    apply (pages.done k bound).same_page
    rw [stackPage_nat (by omega)]
    unfold k
    unfold USER_VA_BASE at stk ⊢
    omega
  · constructor
    · intro hit
      by_cases old : Mapped m i v
      · exact .inr ((segments v sm).mp old)
      have zero := untouched kept sm stk (missing tree sm old)
      have bad : (0 : Addr) = frameBase i v ||| 0x67 := zero.unique hit
      bv_kernel
    · rintro (impossible | seg)
      · exact False.elim (stk impossible)
      · exact kept.prior v sm ((segments v sm).mpr seg)

end Kernel.Proofs.Direct.ProcessLaunch
