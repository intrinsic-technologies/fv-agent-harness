import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecodeQuote
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools
open Transport (CertWalk SafeReturn)

def HighHex4 : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {xs : Bytes},
    Loaded s.external → ReadyToStep s → s.RIP = pcAt 0x4386 → HexSite s →
    Resident s.external (startPtr s) xs → 0x100fe7db0 ≤ (startPtr s).toNat →
    (startPtr s).toNat + xs.length ≤ 0x1013e7db0 →
    memLoad s.external (gpr s 7 + 16) 64 = inputPtr s xs.length →
    (stackTop s).toNat < memoryLimit σ → SafeReturn (stackTop s) →
    ∃ t n, Steps s t n ∧ HexDone s t xs ∧ CertWalk s t

def HighQuoteExit {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (s : X86.State σ) (i n : Nat)
    (r : Option (Bytes × Bytes)) : Prop :=
  ∃ t k, i ≤ k ∧ k ≤ n ∧
    Back s t t.external (if r.isSome then 1 else 0) ∧
    Changed s.external t.external (fun j => Spills s 9 j ∨ QuoteWrites s i k j) ∧
    CertWalk s t ∧
    ∀ bs rest, r = some (bs,rest) →
      i+1+bs.length < k ∧
      field32 t.external (gpr s 6) (i+1) ∧
      Resident t.external (tokenAt i) (bs ++ [0]) ∧
      memLoad t.external (gpr s 7+8) 64 = rawAt k ∧
      ∃ tail, k+tail.length = n ∧ Resident t.external (rawAt k) tail ∧ ws tail = rest

def HighQuote : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {i : Nat} {xs : Bytes} {fuel : Nat},
    Binary.Site quotedCode s 0x40a2 → QuoteInput s i xs →
    xs.length ≤ fuel+1 → SafeReturn (stackTop s) →
    HighQuoteExit s i (i+xs.length) (quoteResult fuel xs)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
