import Harness.Proofs.HighStrcmpSpec
import Harness.Proofs.HighResponseScope
import Harness.Proofs.ServiceDecodePartsMask

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Transport (CertStep CertWalk HighStrcmp SafeReturn)

structure HighStrcmpInvoke : Prop where
  strcmp : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {t u : X86.State σ} {j n : Nat} {xs ys : Bytes},
    Invoke t u 0xe0 j → HighStrcmp → CertStep t u → CText t.external (gpr t 7) xs →
    Fields.CName n ys → gpr t 6 = pcAt n → SafeReturn (pcAt j) →
    ∃ v x, After t v j x ∧ Changed t.external v.external (Spills t 2) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ CertWalk t v
  compareStrings : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {t u : X86.State σ} {j : Nat} {xs ys : Bytes},
    Invoke t u 0xe0 j → HighStrcmp → CertStep t u → CText t.external (gpr t 7) xs →
    CText t.external (gpr t 6) ys → SafeReturn (pcAt j) →
    ∃ v x, After t v j x ∧ Changed t.external v.external (Spills t 2) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ CertWalk t v

end JobChannel.HTTPS.Agent.ServiceElf.Decode
