import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceKeyRegions
import Harness.Proofs.LibTablesGenericSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
variable {σ : Type} [PhysicalMemory σ]

def ProtectedTarget (u : X86.State σ) : Prop :=
  u.RIP ≠ pcAt 0x49b8 ∧ u.RIP ≠ pcAt 0x1a82 ∧
    (u.RIP = pcAt 0x18cc → JobChannel.Gate.gpr u 7 ≠ 0x100de79a4)

structure ProtectedWrite (s u : X86.State σ) : Prop where
  keep : Code.PreservesPrivate s u
  store : LibFoot.GuestStore s u

variable [zone : SiteScope] [Bindings]
  [trans : Translate_Linear_To_Physical.Semantics σ]
  [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s u t : X86.State σ}

inductive ProtectedWalk : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : ProtectedWalk s s
  | cons {s u t : X86.State σ} (step : CertStep s u) (keep : ProtectedWrite s u)
      (target : ProtectedTarget u) (tail : ProtectedWalk u t) : ProtectedWalk s t

theorem ProtectedWalk.one (step : CertStep s u) (keep : ProtectedWrite s u)
    (target : ProtectedTarget u) : ProtectedWalk s u :=
  .cons step keep target (.nil _)

theorem ProtectedWalk.join (left : ProtectedWalk s u) (right : ProtectedWalk u t) :
    ProtectedWalk s t := by
  induction left with
  | nil => exact right
  | cons step keep target _ ih => exact .cons step keep target (ih right)

theorem ProtectedWalk.walk (h : ProtectedWalk s t) : CertWalk s t := by
  induction h with
  | nil => exact .nil _
  | cons step _ _ _ ih => exact .cons step ih

end JobChannel.HTTPS.Agent.ServiceElf.Transport
