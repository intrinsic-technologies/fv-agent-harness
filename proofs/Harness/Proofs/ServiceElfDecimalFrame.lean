import Harness.Proofs.ServiceElfDecimalStep
import Harness.Proofs.Broker.ScratchSpace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Decimal
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep textEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

variable [DataModel σ]

def Slots (s : X86.State σ) :=
  ∀ x : Word, (stackPtr s).toNat ≤ x.toNat + 26 → x.toNat + 19 < (stackPtr s).toNat →
    DataReadable s x 1 ∧ DataWritable s x 1

def Keeps (s t : X86.State σ) :=
  ∀ j ∈ preserved, j ≠ 5 → gpr t j = gpr s j

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Decimal
