import Harness.Proofs.ServiceDecodeDocSetup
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

structure Name (m : σ) (j i : Nat) (key : Bytes) : Prop where
  row : ∃ k, k + key.length < j ∧ field32 m (cell i 8) k ∧ CText m (bump decoded k) key

inductive Previous (m : σ) (j stop : Nat) : Nat → List Bytes → Prop where
  | nil : Previous m j stop stop []
  | cons {i k name names} (advance : i < k) (slot : Name m j i name)
      (link : field32 m (cell i 4) k) (rest : Previous m j stop k names) :
      Previous m j stop i (name::names)

namespace Member

def parse (n : Nat) (names : List Bytes) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (key,tail) ← quoteResult n xs
  guard (names.length < 128 ∧ key ∉ names)
  let 58 :: rest := tail | none
  return (key,ws rest)

def Writes (s : X86.State σ) (i j k : Nat) :=
  ((stackPtr s).toNat ≤ k+2048 ∧ k+488 < (stackPtr s).toNat) ∨
  SpanAt (frameAt s 224) 4 k ∨ SpanAt (frameAt s 120) 24 k ∨
  Moved s k ∨ SpanAt (frameAt s 64) 16 k ∨ SpanAt (cell i 8) 4 k ∨
  (0x1009e7770 + j ≤ k ∧ k < 0x100de7770)

structure Start (s t : X86.State σ) (n i j parent : Nat) (xs : Bytes)
    (names : List Bytes) : Prop extends Core s t 0x31ef n j xs where
  constants : Constants s.external
  fixed : Fixed s t.external n
  row : memLoad t.external (frameAt s 48) 64 = BitVec.ofNat 64 i
  top : gpr t 12 = BitVec.ofNat 64 parent
  lower : 0 < parent
  less : parent < i
  bound : i ≤ 65536
  prior : Previous t.external j i (parent+1) names
  valid : text xs = true

structure Finish (s t u : X86.State σ) (n i j : Nat) (key tail : Bytes) : Prop
    extends Core s u 0x3335 n (n-tail.length) tail where
  diff : Changed t.external u.external (Writes s i j)
  name : Name u.external (n-tail.length) i key

end Member
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
