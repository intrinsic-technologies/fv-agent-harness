import Kernel.Proofs.NanoTimeOrigin

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {m : Ram}
variable {b₀ b c : PlatformState} {i k l h : Nat} {u : Fin 16} {o : StepObs}
variable {id va p : Addr} {v : UInt8} {live : List Ena.RxCompletion}

def Destination (m : Ram) (u : Fin 16) (va p : Addr) :=
  ∃ d, d < 16 ∧ userByteAddress m u (va.toNat+d) true p

def OtherBytes (m : Ram) (u : Fin 16) (va p : Addr) :=
  (∃ r, (c6iMetalLayout.slotRange r).contains p) ∧ ¬ Destination m u va p

theorem Target.address (t : Target m u e k id va p v) : Destination m u va p := by
  obtain ⟨_,d,hd,addr,_⟩ := t
  exact ⟨d,hd,addr⟩

theorem Destination.slot (t : Destination m u va p) : (c6iMetalLayout.slotRange u).contains p := by
  obtain ⟨_,_,addr⟩ := t
  exact userByteAddress_in_slot addr

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
