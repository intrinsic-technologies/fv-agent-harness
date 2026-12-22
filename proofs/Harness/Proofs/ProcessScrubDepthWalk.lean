import Harness.Proofs.ProcessScrubStackWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]

inductive DepthWalk (top : Nat) : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : DepthWalk top s s
  | cons {s u t : X86.State σ} (step : stepTo s u)
      (le : (stackPtr s).toNat ≤ top) (tail : DepthWalk top u t) : DepthWalk top s t

namespace DepthWalk
variable {top larger : Nat} {s u t : X86.State σ}

theorem one (step : stepTo s u) (le : (stackPtr s).toNat ≤ top) : DepthWalk top s u :=
  .cons step le (.nil _)

theorem join (left : DepthWalk top s u) (right : DepthWalk top u t) : DepthWalk top s t := by
  induction left with
  | nil => exact right
  | cons step le _ ih => exact .cons step le (ih right)

theorem mono (walk : DepthWalk top s t) (le : top ≤ larger) : DepthWalk larger s t := by
  induction walk with
  | nil => exact .nil _
  | cons step bound _ ih => exact .cons step (Nat.le_trans bound le) ih

end DepthWalk
end JobChannel.HTTPS.Agent.ServiceElf.Transport
