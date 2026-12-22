import Kernel.Proofs.FamilyWait4Strong
import Kernel.Proofs.SysTransitionTrapOrigin
import Kernel.Proofs.FamilyWait4Effects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FamilyWait4 (Stack)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j : Nat}

theorem waitOriginAt (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (res : HighCert.TrapResult (fun _ => False) w e a
      (fun y => ∃ z : View, WaitDone (retrySp idle) (Direct.HighCert.mask w (view a))
        (roundSlot first n) z ∧ Direct.HighCert.Shadow w z y) c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState c) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e c) := by
  rcases h.facts.origin with ⟨r,ks⟩ | ⟨hu,r,ctx⟩
  · exact .inl ⟨r,KernelState.ofTrapResult ks res kc⟩
  · have hw : valid w := h.facts.boot.1
    have stack : Stack (retrySp idle) := .inr (retrySp.choice idle)
    obtain ⟨ready,_,kept,data,caches,backing,y,⟨z,done,sh⟩,_,stable⟩ := res
    have fr := waitActual hw stack done sh stable
    have ss : c.cpu.SS = a.cpu.SS := by
      rcases ctx.ss with k0 | ⟨old,n0⟩
      · exact (caches.ss k0).trans k0.symm
      · exact (caches.null old n0).trans n0.symm
    exact .inr ⟨hu,r,ctx.transfer ready.toReady (fun p hp => backing p (h.facts.back p hp))
      kept data (caches.cs ctx.cs) ss (fr.mono fun _ => kept_boot stack)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
