import Harness.Proofs.ServiceDecodeDocRow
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

def Archive.record (book : Archive) (r : Node) : Archive :=
  fun i => if i = r.index then r else book i

structure Forest (m : σ) (raw : Bytes) (book : Archive) (i n j : Nat) : Prop where
  range : i ≤ n
  index : ∀ l, i ≤ l → l < n → (book l).index = l
  below : ∀ l, i ≤ l → l < n → (book l).next ≤ n
  stop : ∀ l, i ≤ l → l < n → (book l).stop ≤ j
  shape : ∀ l, i ≤ l → l < n → Shape raw (book l)
  row : ∀ l, i ≤ l → l < n → Row m (book l)
  kids : ∀ l, i ≤ l → l < n → ∀ k ∈ (book l).kids,
    l < k.index ∧ k.index < (book l).next ∧ (book k.index).toKid = k

structure Kids (m : σ) (book : Archive) (kind i n j : Nat) (ks : List Kid) : Prop where
  ordered : Ordered i n 0 ks
  live : ∀ k ∈ ks, i ≤ k.index ∧ k.index < k.next ∧ k.next ≤ n ∧
    k.stop < j ∧ (book k.index).toKid = k
  names : kind = 1 → ∀ k ∈ ks, Name m j k.index k.key
  previous : kind = 1 → Previous m j n i (ks.map Kid.key)
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
