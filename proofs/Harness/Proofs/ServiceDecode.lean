import Harness.Proofs.ServiceDecodeCandidate
import Harness.Proofs.ServiceDecodePureOutput
import Harness.Proofs.ServiceDecodePureLoop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

def fn (raw : Bytes) : Bytes × Bytes := candidate raw

theorem candidate_decoded (raw : Bytes) :
    History.Decoded (Controller.owner .primeCounting).model raw (candidate raw) := by
  unfold candidate
  split
  next valid =>
    have plan := Doc.Pure.planValid valid.2
    cases eq : Doc.plan raw with
    | none => exact ⟨fun ne => (ne rfl).elim⟩
    | some pair =>
      obtain ⟨book,limit⟩ := pair
      rw [eq,Doc.Pure.Valid] at plan
      exact plan.output valid.1
  next => exact ⟨fun ne => (ne rfl).elim⟩

theorem fn_decoded (raw : Bytes) :
    History.Decoded (Controller.owner .primeCounting).model raw (fn raw) :=
  candidate_decoded raw

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  [Separate σ] [StackModel σ] {s : X86.State σ} {raw : Bytes}

end JobChannel.HTTPS.Agent.ServiceElf.Decode
