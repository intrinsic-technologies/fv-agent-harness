import Harness.Proofs.ProcessTransportSendWrites
import Harness.Proofs.ProcessTransportPollResult

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {top depth : Nat}

theorem SendWrites.poll (d : SendWrites s t top depth) : Poll.Writes s t top depth :=
  ⟨d.toChange,fun x hi low => d.gap x hi (by omega),d.guard⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
