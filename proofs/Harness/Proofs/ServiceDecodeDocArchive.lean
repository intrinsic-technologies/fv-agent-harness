import Harness.Proofs.ServiceDecodeDocLex
import Harness.Proofs.ServiceDecodeDocMember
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
  {raw buf bs xs ys : Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

open Provider (Value)

structure Kid where
  index : Nat
  kind : Nat
  key : Bytes
  start : Nat
  stop : Nat
  next : Nat
  string : Option Bytes
  value : Value

structure Node extends Kid where
  kids : List Kid

def objectValue (kids : List Kid) : Value := .obj (kids.map fun k => (k.key,k.value))

def containerValue (kind : Nat) (kids : List Kid) : Value :=
  if kind = 1 then objectValue kids else .arr (kids.map Kid.value)

def slice (raw : Bytes) (a b : Nat) := (raw.drop a).take (b-a)
def Kid.chunk (r : Kid) (raw : Bytes) := slice raw r.start r.stop

inductive Ordered : Nat → Nat → Nat → List Kid → Prop where
  | nil {i a : Nat} : Ordered i i a []
  | cons {i n a : Nat} {r : Kid} {rs : List Kid} (idx : r.index = i) (space : a ≤ r.start)
      (tailRows : Ordered r.next n (r.stop+1) rs) : Ordered i n a (r::rs)

structure Shape (raw : Bytes) (r : Node) : Prop where
  advance : r.index < r.next
  nonempty : r.start < r.stop
  bound : r.stop ≤ raw.length
  meaning : Atom.Meaning r.kind r.string r.value
  ordered : Ordered (r.index+1) r.next 0 r.kids
  obj : r.kind = 1 → r.value = objectValue r.kids ∧ (r.kids.map Kid.key).Nodup ∧
    History.Segment (r.toKid.chunk raw) r.value.render
  arr : r.kind = 2 → r.value = .arr (r.kids.map Kid.value)

structure Stored (m : σ) (r : Node) : Prop where
  tag : field32 m (cell r.index 0) r.kind
  link : Close.Link m r.index r.next r.stop
  start : r.kind ≠ 3 → field32 m (cell r.index 12) r.start
  data : ∀ bs, r.string = some bs → StringRow m r.index bs
  names : r.kind = 1 → ∀ k ∈ r.kids, Fields.KeyRow m k.index k.key

abbrev Archive := Nat → Node

structure Complete (m : σ) (raw : Bytes) (book : Archive) (limit : Nat) : Prop where
  lower : 1 < limit
  upper : limit ≤ 65537
  sentinel : Sentinel m
  index : ∀ i, 0 < i → i < limit → (book i).index = i
  below : ∀ i, 0 < i → i < limit → (book i).next ≤ limit
  shape : ∀ i, 0 < i → i < limit → Shape raw (book i)
  stored : ∀ i, 0 < i → i < limit → Stored m (book i)
  kids : ∀ i, 0 < i → i < limit → ∀ k ∈ (book i).kids,
    i < k.index ∧ k.index < (book i).next ∧ (book k.index).toKid = k

def Archive.tree (book : Archive) (i : Nat) := (book i).value

def Archive.member (book : Archive) (k : Kid) : Fields.Member :=
  ⟨k.index,k.key,k.kind,(book k.index).kids.map Kid.kind⟩

def Archive.table (book : Archive) (limit : Nat) : Table :=
  ⟨limit,fun i => if i = 0 then ⟨0,0,none,[]⟩ else
    let r := book i
    ⟨r.kind,r.next,r.string,r.kids.map book.member⟩⟩

def Archive.chunks (book : Archive) (raw : Bytes) (a : Nat) :=
  (book a).kids.map (fun k => k.chunk raw)
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
