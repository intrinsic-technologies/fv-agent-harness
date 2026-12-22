import Kernel.Proofs.FamilyVectorsPollReturn
import Kernel.Proofs.FamilyVectorsPollClock
import Kernel.Proofs.FamilyVectorsPollWiden

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.check_sign
stack_read Borrow.Poll.infinite_timeout
stack_read Borrow.Poll.finite_timeout
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep WideKeep filter_nat pipe_nat widen_kfree)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t v : Addr} {x y : View} {C : Prop} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop}

theorem store_park {a : Addr} {k : Nat} {w : BitVec k} (i : Fin 16)
    (ha : a.toNat = 0x20d210 + 912 * i.val + 768) (hk : k/8 ≤ 8) :
    ∀ p b, (p,b) ∈ (Write.store a w).journal → ¬ ParkKeep p := by
  intro p b mem hp
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p w b).mp mem
  have := i.isLt
  have pe : (a + BitVec.ofNat 64 j).toNat = 0x20d210 + 912 * i.val + 768 + j := by
    rw [addr_sum _ _ (by omega),ha]
  rcases hp with ⟨f,e⟩ | hw | hw | ⟨q,hw⟩ | ⟨q,hw⟩
  · have := congrArg BitVec.toNat e
    rw [pe,filter_nat] at this
    omega
  · unfold Window at hw; rw [pe] at hw; omega
  · unfold Window at hw; rw [pe] at hw; omega
  · have := q.isLt
    unfold Window at hw; rw [pe] at hw; omega
  · have := q.isLt
    unfold BootRow Window at hw; rw [pe,pipe_nat] at hw; omega

theorem store_widen {a : Addr} {k : Nat} {w : BitVec k} (i : Fin 16)
    (ha : a.toNat = 0x20d210 + 912 * i.val + 768) (hk : k/8 ≤ 8) :
    ∀ p b, (p,b) ∈ (Write.store a w).journal → ¬ WideKeep p := by
  intro p b mem hp
  rcases hp with park | pass
  · exact store_park i ha hk p b mem park
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p w b).mp mem
  have := i.isLt
  have pe : (a + BitVec.ofNat 64 j).toNat = 0x20d210 + 912 * i.val + 768 + j := by
    rw [addr_sum _ _ (by omega),ha]
  rcases pass with (u|⟨q,r⟩)|pid|(c|d)|budget|admin
  · unfold Window at u; rw [pe] at u; omega
  · have := q.isLt; unfold Window at r; rw [pe] at r; omega
  · unfold Window at pid; rw [pe] at pid; omega
  · unfold Window at c; rw [pe] at c; omega
  · unfold Window at d; rw [pe] at d; omega
  · unfold NetRun.BudgetBytes Window at budget; rw [pe] at budget; omega
  · unfold Window at admin; rw [pe] at admin; omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
