import Kernel.Proofs.FamilyVectorsPollCase
import Kernel.Proofs.FamilyWait4Strong

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord ParkKeep WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z : View} {m0 : Ram}

theorem canNet_inside (st : Stack t) : Inside (pollFrame i t) 0x20d4d0#64 (32/8) := by
  have := st.lo
  have dn := deadline_nat i
  refine ⟨by decide,by decide,fun p lo hi => ⟨?_,?_⟩⟩
  · simp only [BitVec.reduceToNat] at lo hi
    unfold offStack Window
    omega
  · simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    rw [dn]
    omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
