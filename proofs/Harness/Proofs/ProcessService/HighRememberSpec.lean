import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecodeRememberState
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

def HighRemember : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {i : Nat} {seen : List Bytes} {opt : Option Bytes},
    Binary.Site rememberCode s 0x45e6 → CalleeArgs s → Seen s.external seen →
    dword s 7 = BitVec.ofNat 32 i → i ≤ 65536 →
    (i ≠ 0 → MaybeString s.external i opt) → SafeReturn (stackTop s) →
    (if i = 0 then ∃ u, RememberDone s u seen seen 1 ∧ CertWalk s u else
     match opt with
     | none => ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u
     | some bs =>
       if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
         ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u
       else ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
