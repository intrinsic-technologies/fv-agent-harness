import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecodeLabel
import Harness.Proofs.ServiceDecodeAdd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (SafeReturn CertWalk)

variable [zone : Transport.SiteScope]

def HighLabel : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {i : Nat} {opt : Option Bytes},
    Binary.Site labelCode s 0x46de → CalleeArgs s →
    dword s 7 = BitVec.ofNat 32 i → i ≤ 65536 → MaybeString s.external i opt →
    SafeReturn (stackTop s) →
    ∃ u, LabelDone s u (labelValue opt (dword s 6).toNat (dword s 2)) ∧ CertWalk s u

def HighAdd : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s ancestor : X86.State σ} {num size tag id data : Nat} {xs ys : Bytes},
    Binary.Site stageCode s 0x48b6 → AddArgs s ancestor num size tag id data xs ys →
    SafeReturn (stackTop s) →
    if num < 8 ∧ size + added id xs ys ≤ 1048576 then
      ∃ u, AddSuccess s u ancestor num size tag id data xs ys ∧ CertWalk s u
    else
      ∃ u, Back s u u.external 0 ∧ Changed s.external u.external (Spills s 9) ∧ CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
