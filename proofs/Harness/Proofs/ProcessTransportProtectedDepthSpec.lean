import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.ProcessScrubDepthWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
local notation "Fr" => Launch.Machine.Frame

def StableCopyCallApartDepth : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {i j n : Nat} {vs : List Word} {bs : Bytes},
    Fr s i (n+2) vs → Pushed s t 0x1f (pcAt j) → CertStep (zone := SiteScope.noFill) s t → SafeReturn (pcAt j) →
    (pcAt j).toNat < 0x100100000 → WritableRange s (gpr s 7) bs.length →
    ByteSource s (gpr s 6) bs → Launch.Machine.textEnd ≤ (gpr s 7).toNat →
    (((gpr s 6).toNat + bs.length ≤ (stackPtr s).toNat-16 ∨
        (stackPtr s).toNat ≤ (gpr s 6).toNat) ∧
      ((gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bs.length ≤ (gpr s 6).toNat) ∧
      (gpr s 6).toNat + bs.length ≤ 2^64) →
    (gpr s 7).toNat + bs.length ≤ Binary.floor → gpr s 2 = BitVec.ofNat 64 bs.length →
    Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat →
    (0x10002f280 ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + bs.length ≤ 0x100060130) →
    ProtectedOffset j → ∃ u, CertCopied s u j (n+2) vs bs ∧ CleanProtectedWalk s u ∧
      StableWalk (stackPtr s).toNat s u ∧ DepthWalk (stackPtr s).toNat s u

def StableCopyCallDepth : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s t : X86.State σ} {i j n : Nat} {vs : List Word} {bs : Bytes},
    Fr s i (n+2) vs → Pushed s t 0x1f (pcAt j) → CertStep (zone := SiteScope.noFill) s t → SafeReturn (pcAt j) →
    (pcAt j).toNat < 0x100100000 → WritableRange s (gpr s 7) bs.length →
    ByteSource s (gpr s 6) bs → Launch.Machine.textEnd ≤ (gpr s 7).toNat →
    (gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat →
    (gpr s 7).toNat + bs.length ≤ Binary.floor → gpr s 2 = BitVec.ofNat 64 bs.length →
    Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat →
    (0x10002f280 ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + bs.length ≤ 0x100060130) →
    ProtectedOffset j → ∃ u, CertCopied s u j (n+2) vs bs ∧ CleanProtectedWalk s u ∧
      StableWalk (stackPtr s).toNat s u ∧ DepthWalk (stackPtr s).toNat s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
