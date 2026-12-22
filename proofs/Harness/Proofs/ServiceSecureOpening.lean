import Harness.Proofs.ServiceSecureHandshake
import Harness.Proofs.ServiceSecureStartStack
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

namespace Setup

variable {first : Clock.Reading} {ra : Word}

structure Opening (env : Environment σ) (s t : X86.State σ) (ra : Word) (first : Clock.Reading) : Prop where
  point : State t 0x1340
  path : ∃ a b, Mixed env s t [.syscall a b] ∧ Clock.Response a b first
  sample : gpr t 0 = first.ns
  delta : Delta s t (stackPtr s).toNat
  flags : SameFlags s t
  arena : ZeroArena s.external → ZeroArena t.external
  dist : (stackPtr t).toNat + 72 = (stackPtr s).toNat
  upper : Upper t (stackPtr t + 24) (startBank s ra)
  low : Binary.floor ≤ (stackPtr t + 24).toNat
  stack : stackPtr t + 24 + 8 + 8 + 8 + 8 + 8 + 8 = stackPtr s

variable [StackModel σ] [Separate σ]

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
