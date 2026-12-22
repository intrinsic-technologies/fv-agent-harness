import Harness.Proofs.ServiceDecodeParts

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open _root_.JobChannel.Harness

inductive ArrayRows (tab : Table) (tree : Nat → Provider.Value) (stop : Nat) :
    Nat → List Provider.Value → Prop where
  | nil : ArrayRows tab tree stop stop []
  | cons {i vs} (step : i < (tab.row i).next) (le : (tab.row i).next ≤ stop)
      (rest : ArrayRows tab tree stop (tab.row i).next vs) :
      ArrayRows tab tree stop i (tree i :: vs)

def objectFields (tree : Nat → Provider.Value) (ms : List Fields.Member) : Provider.Members :=
  ms.map fun m => (m.name,tree m.index)

structure TableModel (tab : Table) (tree : Nat → Provider.Value) : Prop where
  root : 1 < tab.limit
  zero : (tab.row 0).kind = 0
  absent : (tab.row 0).string = none
  next : ∀ i, 0 < i → i < tab.limit → i < (tab.row i).next ∧ (tab.row i).next ≤ tab.limit
  obj : ∀ i, 0 < i → i < tab.limit → (tab.row i).kind = 1 →
    tree i = .obj (objectFields tree (tab.row i).members) ∧
    ((tab.row i).members.map Fields.Member.name).Nodup ∧
    ∀ m ∈ (tab.row i).members,
      i < m.index ∧ m.index < (tab.row i).next ∧ m.kind = (tab.row m.index).kind
  arr : ∀ i, 0 < i → i < tab.limit → (tab.row i).kind = 2 →
    ∃ vs, tree i = .arr vs ∧ ArrayRows tab tree (tab.row i).next (i+1) vs
  str : ∀ i, 0 < i → i < tab.limit → ∀ bs, (tab.row i).string = some bs →
    tree i = .str bs ∧ text bs = true
  null : ∀ i, 0 < i → i < tab.limit → (tab.row i).kind = 4 → tree i = .null
  disabled : ∀ i, 0 < i → i < tab.limit → (tab.row i).kind = 7 → tree i = .flag false

namespace Projection

def remember (tab : Table) (i : Nat) (seen : List Bytes) : Option (List Bytes) :=
  if i = 0 then some seen else
  match (tab.row i).string with
  | none => none
  | some bs => if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
      some (seen ++ [bs]) else none

def output (tab : Table) (model : Bytes) : Option (Nat × List Bytes) := do
  let f ← tab.fields 1
  guard (0 < f.bits.toNat ∧ f.bits.toNat ≤ 511)
  guard ((tab.row (f.get 0)).string = some (literal "completed"))
  guard ((tab.row (f.get 1)).kind = 2)
  guard (f.get 2 = 0 ∨ (tab.row (f.get 2)).kind = 4)
  guard (f.get 3 = 0 ∨ (tab.row (f.get 3)).kind = 4)
  guard (f.get 4 = 0 ∨ (tab.row (f.get 4)).string = some (literal "response"))
  let seen ← remember tab (f.get 5) []
  guard (f.get 6 = 0 ∨ ((tab.row (f.get 6)).string = some model ∧ model ≠ [] ∧ model.length ≤ 1048576))
  guard (f.get 7 = 0 ∨ (tab.row (f.get 7)).kind = 1)
  guard (f.get 8 = 0 ∨ (tab.row (f.get 8)).kind = 5)
  return (f.get 1,seen)

def call (tab : Table) (f : Fields.Index) (seen : List Bytes) (items : List Item) :
    Option (List Bytes × List Item) := do
  let id ← (tab.row (f.get 14)).string
  guard (id ≠ [] ∧ id.length ≤ 64)
  let args ← (tab.row (f.get 16)).string
  guard (args ≠ [] ∧ args.length ≤ 65536)
  guard (id.all idChar)
  let seen' ← remember tab (f.get 14) seen
  let name ← (tab.row (f.get 15)).string
  let tool ← Provider.byName name
  guard (items.length < 8 ∧ (serialize items).length + added (f.get 14) id args ≤ 1048576)
  return (seen', items ++ [.call ⟨tool,id,args⟩])

def item (tab : Table) (i : Nat) (seen : List Bytes) (items : List Item) :
    Option (List Bytes × List Item) := do
  let f ← tab.fields i
  guard (f.bits ≠ 0)
  guard (f.get 0 = 0 ∨ (tab.row (f.get 0)).string = some (literal "completed"))
  let seen' ← remember tab (f.get 5) seen
  let kind := (tab.row (f.get 9)).string
  if kind = some (literal "function_call") then
    guard (f.bits &&& 0xfffffdde = 0x1c000)
    call tab f seen' items
  else if kind = some (literal "message") then
    guard (f.bits &&& 0xfffffdde = 0xc00)
    guard ((tab.row (f.get 10)).string = some (literal "assistant"))
    let out ← Parts.parts tab true (literal "output_text") (f.get 11) items
    return (seen',out)
  else if kind = some (literal "reasoning") then
    guard (f.bits &&& 0xffffc5de = 0)
    let interim ← Parts.parts tab false (literal "summary_text") (f.get 12) items
    let out ← Parts.parts tab false (literal "reasoning_text") (f.get 11) interim
    guard (Parts.textValid true (tab.row (f.get 13)).string)
    return (seen',out)
  else none

def loop (tab : Table) (stop : Nat) :
    Nat → Nat → List Bytes → List Item → Option (List Item)
  | 0, _, _, _ => none
  | fuel+1, i, seen, items => do
    let (seen',out) ← item tab i seen items
    if (tab.row i).next < stop then loop tab stop fuel (tab.row i).next seen' out
    else some out

def project (tab : Table) (model : Bytes) : Option (Nat × List Item) := do
  let (a,seen) ← output tab model
  guard (a+1 < (tab.row a).next)
  let out ← loop tab (tab.row a).next 128 (a+1) seen []
  guard (out ≠ [])
  return (a,out)

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
