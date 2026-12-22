import Harness.Proofs.ServiceSecureReadFinal
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable {first last : Clock.Reading} {xs : Bytes}

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem emptyBlock (s : X86.State σ) : Resident s.external inBuf [] :=
  fun i h => False.elim (Nat.not_lt_zero i h)

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
