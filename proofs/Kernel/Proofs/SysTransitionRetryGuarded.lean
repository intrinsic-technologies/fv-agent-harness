import Kernel.Proofs.SlotModelRetryRule
import Kernel.Proofs.SysTransitionRetry

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l t : Nat} {b a c : PlatformState} {i u : Fin 16} {sp : Addr} {x : View}

theorem Retry.log (h : Retry i sp x) :
    Avoids RetryBytes (Write.store sp 0x20858a#64).journal := by
  have lo : 0x123fea8 ≤ sp.toNat := by rcases h.stack with rfl | rfl <;> decide
  have hi : sp.toNat ≤ 0x123fec8 := by rcases h.stack with rfl | rfl <;> decide
  have safe : Avoids SlotModel.LoaderBoundary.Protected (Write.store sp 0x20858a#64).journal :=
    SlotModel.LoaderBoundary.protectedStore (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
      (by unfold Separate; simp only [BitVec.reduceToNat]; omega) (by omega) (by omega)
  refine ⟨safe.1,?_⟩
  rintro p v mem (guard|bss)
  · exact safe.2 p v mem guard
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff sp p 0x20858a#64 v).mp mem
  unfold inBSS at bss
  rw [addr_sum _ _ (by omega)] at bss
  omega

theorem Retry.guarded (h : Retry i sp x) : RetrySafe.Proof 2 x (RetryCaller i sp x) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip20857e with [Direct.Form.lea,h.off,proc_addr]
  refine AvoidCert.call ip208585 0x208280 0x20858a (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rcases h.stack with rfl | rfl <;> slot_guard [h.top]
  · simpa [h.top,BitVec.add_sub_cancel] using h.log
  apply AvoidCert.done
  refine RetryCaller.ofCall h rfl (by simp) (by simp [h.top,BitVec.add_sub_cancel]) ?_
    (by simp [h.top,BitVec.add_sub_cancel])
  intro j hj away
  simp at away
  simp [Ne.symm away.1,Ne.symm away.2]

end Kernel.Proofs.Direct.SlotModel.SysTransition
