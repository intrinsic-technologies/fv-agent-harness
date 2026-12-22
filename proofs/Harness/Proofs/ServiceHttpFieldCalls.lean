import Harness.Proofs.ServiceHttpPrepareField
import Harness.Proofs.ServiceHttpEqual
import Harness.Proofs.ServiceHttpSize

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Secure (globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j k n lo hi : Nat} {h : Fields}
    {xs ys name value : Bytes} {x : Word} {ans : Option Nat}

theorem moveString (p : CStringAt s x xs) (ch : Binary.Change s t lo hi)
    (fit : x.toNat + xs.length + 1 ≤ globalEnd) (lower : globalEnd ≤ lo)
    (bound : lo ≤ 2^64) : CStringAt t x xs :=
  ⟨p.src.move ch (by rw [List.length_append,List.length_singleton]; omega) bound,p.clean⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
