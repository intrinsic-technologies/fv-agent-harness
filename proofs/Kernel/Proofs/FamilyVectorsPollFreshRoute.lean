import Kernel.Proofs.RunGuardFreshEntry
import Kernel.Proofs.FamilyVectorsPollInvalid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.LoaderBoundary (AvoidCert)
open Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem routedPoll (o : SysTransition.Origin s j i ip x) (nr : regRax (s j).cpu = 30) :
    SysTransition.History.Safe.Proof 183 x (fun u =>
      ∃ y, SysTransition.Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  apply (SysTransition.History.Safe.poll_dispatch f.toCaller num).weaken
  intro u hu
  exact ⟨y,f,by rw [nr]; exact hu⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
