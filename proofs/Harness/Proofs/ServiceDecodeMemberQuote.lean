import Harness.Proofs.ServiceDecodeDocSetup
import Harness.Proofs.ServiceDecodeProjectInvoke
import Harness.Proofs.ServiceDecodeToken
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

def QuoteArea (s : X86.State σ) (x : Word) : Prop :=
  x = frameAt s 224 ∨ (0x1008a7764 ≤ x.toNat ∧ x.toNat+4 ≤ 0x1009e7770)

def QuotedWrites (s t : X86.State σ) (x : Word) (j k addr : Nat) :=
  Spills t 10 addr ∨ Moved s addr ∨ SpanAt x 4 addr ∨
    (0x1009e7770+j+1 ≤ addr ∧ addr < 0x1009e7770+k)

structure Quoted (s t v : X86.State σ) (x : Word) (ret n j k : Nat) (xs : Bytes) : Prop
    extends InReply s v ret 0 where
  lower : j ≤ k
  upper : k ≤ n
  call : After t v ret (if (quoteResult n xs).isSome then 1 else 0)
  changed : Changed t.external v.external (QuotedWrites s t x j k)
  success : ∀ bs rest, quoteResult n xs = some (bs,rest) →
    j+1+bs.length < k ∧ field32 v.external x (j+1) ∧ CText v.external (tokenAt j) bs ∧
    memLoad v.external (pos s) 64 = rawAt k ∧
    ∃ tail, k+tail.length = n ∧ Resident v.external (rawAt k) tail ∧ ws tail = rest

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
