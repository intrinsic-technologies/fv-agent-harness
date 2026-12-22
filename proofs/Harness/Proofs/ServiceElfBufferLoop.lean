import Harness.Proofs.ServiceElfBufferGuard
import Harness.Proofs.ServiceElfUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep textEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

def copyCode : Region :=
  ⟨0x1cb,[0x44,0x8a,0x04,0x0e,0x44,0x88,0x04,0x08,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xf0]⟩

omit [Bindings] in
theorem copyPin : copyCode.found image := sectionAt (by decide +kernel)

variable [DataModel σ] [Separate σ] {k : Nat}

def loopPC (k n : Nat) := if k = n then 0x1db else 0x1cb

end JobChannel.HTTPS.Agent.ServiceElf.Buffer
