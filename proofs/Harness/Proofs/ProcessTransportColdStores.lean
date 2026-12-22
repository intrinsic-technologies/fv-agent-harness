import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.LibTablesGenericSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open X86 X86.Machine X86.Helpers X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s u t : X86.State σ}

inductive PageStores : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : PageStores s s
  | cons {s u t : X86.State σ} (step : CertStep s u) (store : LibFoot.GuestStore s u)
      (tail : PageStores u t) : PageStores s t

theorem PageStores.one (step : CertStep s u) (store : LibFoot.GuestStore s u) :
    PageStores s u := .cons step store (.nil _)

theorem PageStores.join (left : PageStores s u) (right : PageStores u t) : PageStores s t := by
  induction left with
  | nil => exact right
  | cons step store _ ih => exact .cons step store (ih right)

theorem PageStores.walk (h : PageStores s t) : CertWalk s t := by
  induction h with
  | nil => exact .nil _
  | cons step _ _ ih => exact .cons step ih

end JobChannel.HTTPS.Agent.ServiceElf.Transport
