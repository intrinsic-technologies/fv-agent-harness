import Harness.Proofs.ServiceElfDecimalFrame
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Buffer Http.Cpu
open ToolsArgs (CStringAt)

structure BufferGuest : Prop where
  put : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {ra d base used cap : Word} {xs : Bytes},
    Saved s 0x190 1 [ra] → ra.toNat < memoryLimit σ → Args s d base used cap xs →
    SafeReturn ra → ∃ t, Appended s t ra d base used xs ∧ CertWalk s t
  str : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {ra d base used cap : Word} {xs : Bytes},
    Saved s 0x1e8 1 [ra] → ra.toNat < memoryLimit σ → Space s d base used cap xs →
    CStringAt s (gpr s 6) xs → (gpr s 6).toNat + xs.length + 9 ≤ (stackPtr s).toNat →
    SafeReturn ra → ∃ t, Appended s t ra d base used xs ∧ CertWalk s t
  udec : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ]
    {s : X86.State σ} {ra d base used cap : Word} {n : Nat},
    Saved s 0x204 7 [ra] → ra.toNat < memoryLimit σ → Space s d base used cap (Http.decimal n) →
    gpr s 6 = BitVec.ofNat 64 n → n ≤ 4194304 → Decimal.Slots s →
    SafeReturn ra → ∃ t, Appended s t ra d base used (Http.decimal n) 56 ∧ CertWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.Transport
