import Harness.Proofs.ServiceDecodeDocWord
import Harness.Proofs.ServiceDecodeDocExit
import Harness.Proofs.ServiceDecodeTree
import Harness.Proofs.ServiceDecodeToken
import Harness.Proofs.SpecSupport.Service.DecodeNumberScan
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

open Provider (Value Token)
namespace Atom

structure Output where
  kind : Nat
  string : Option Bytes
  value : Value
  descend : Bool
  rest : Bytes

def container (kind : Nat) (xs : Bytes) : Output :=
  let value := if kind = 1 then Value.obj [] else Value.arr []
  if (ws xs).head? = some (Close.delimiter kind) then
    ⟨kind,none,value,false,(ws xs).tail⟩
  else ⟨kind,none,value,true,ws xs⟩

def literalValue (b : UInt8) : Value :=
  if b = 110 then .null else .flag (b == 116)

def parse (n : Nat) (xs : Bytes) : Option Output :=
  match xs with
  | [] => none
  | b::tail =>
    if b = 34 then (quoteResult n xs).map fun (bs,rest) => ⟨3,some bs,.str bs,false,rest⟩
    else if b = 91 then some (container 2 tail)
    else if b = 123 then some (container 1 tail)
    else if b = 102 ∨ b = 110 ∨ b = 116 then
      (letters (wordBytes b) xs).map fun rest => ⟨wordTag b,none,literalValue b,false,ws rest⟩
    else (Number.scan xs).map fun (k,len) => ⟨k,none,.num (xs.take len),false,ws (xs.drop len)⟩

def opener (kind : Nat) : Token := if kind = 1 then .leftObj else .leftArr

structure Meaning (kind : Nat) (str : Option Bytes) (val : Value) : Prop where
  small : kind < 32
  string : kind = 3 ↔ str.isSome = true
  textValue : ∀ bs, str = some bs → val = .str bs ∧ text bs = true
  nullValue : kind = 4 → val = .null
  disabled : kind = 7 → val = .flag false

structure Sound (xs : Bytes) (o : Output) : Prop where
  suffix : text o.rest = true
  shorter : o.rest.length < xs.length
  split : xs = xs.take (xs.length-o.rest.length) ++ o.rest
  meaning : Meaning o.kind o.string o.value
  openCase : o.descend = true → (o.kind = 1 ∨ o.kind = 2) ∧
    History.Segment (xs.take (xs.length-o.rest.length)) [opener o.kind]
  leaf : o.descend = false →
    (∀ d, Deep (d+1) o.value) ∧
    TokenSpan (xs.take (xs.length-o.rest.length)) o.value.render ∧
    (o.kind = 1 → o.value = .obj [] ∧
      History.Segment (xs.take (xs.length-o.rest.length)) o.value.render) ∧
    (o.kind = 2 → o.value = .arr [])

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
