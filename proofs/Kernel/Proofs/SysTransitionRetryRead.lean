import Kernel.Proofs.SysTransitionRetryWrite
import Kernel.Proofs.PrepQuietReadSecure

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (Logged StartDetail)
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp RetryFrame carry_prior)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k t n : Nat}
  {a b pre : PlatformState} {idle : Bool} {first : Nat} {ret sp s : Addr}
  {u : Option (Fin 16)} {i : Fin 16}

theorem untouched_low {a : Addr} {len : Nat} (base : Inside Inputs a len)
    (hi : a.toNat + len ≤ 0x211d60)
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8) :
    Inside (fun p => Inputs p ∧ SysRead.untouched (sp-56) p) a len := by
  refine ⟨base.1,base.2.1,fun p l h => ⟨base.2.2 p l h,⟨?_,?_⟩,by omega,.inl (by omega)⟩⟩
  all_goals rcases st with rfl | rfl <;> unfold Window <;>
    (try simp only [BitVec.reduceToNat,BitVec.reduceSub]) <;> omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
