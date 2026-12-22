import Kernel.Proofs.FamilyVectorsPollMask
import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.FamilyVectorsPollChain
import Kernel.Proofs.FamilyVectorsPollTyped

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16}

theorem retry_stack_cases (idle : Bool) :
    Schedule.retrySp idle = 0x123fec8 ∨ Schedule.retrySp idle = 0x123fea8 := by
  cases idle
  · exact .inl rfl
  · exact .inr rfl

theorem retrySp_stack (idle : Bool) : Stack (Schedule.retrySp idle) := by
  rcases retry_stack_cases idle with h | h <;> rw [h] <;> exact ⟨by decide,by decide⟩

theorem tx_stack {t : Addr} (st : Stack t) {m : Ram} {va : Addr} {n : Nat} (hn : n ≤ 256)
    {p : Addr} {v : UInt8}
    (log : Direct.UserCopy.Bulk.journal false m i va (t-344) n p v) : pollJ i p v := by
  simp only [Direct.UserCopy.Bulk.journal] at log
  obtain ⟨off,lt,eq,_⟩ := log
  refine .inl ?_
  rw [eq]
  exact st.array.byte off (by omega)

theorem slot_pages_low (i : Fin 16) {q : Addr} (hq : SlotInit.pages i q) : q.toNat < 2^32 := by
  have hb : ∀ i : Fin 16, (c6iMetalLayout.slotPml4 i).toNat + 67*4096 < 2^32 := by decide
  have := hb i
  unfold SlotInit.pages Window at hq
  omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
