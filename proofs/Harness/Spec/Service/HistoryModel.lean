import Harness.Spec.Service.HistorySegment
import Harness.Spec.Service.HistoryField
import Harness.Spec.Agent.ControllerConfig

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.History
open _root_.JobChannel.Harness Provider

def config (task : Bytes) : Harness.Config := { Controller.owner .primeCounting with task }

def firstBytes : Bytes :=
  literal r#"{"model":"# ++ quoted (config []).model ++
  literal r#","instructions":"# ++ quoted (config []).instructions ++
  literal r#","input":[{"type":"message","role":"user","content":[{"type":"input_text","text":"#

def controllerEnd := (config []).last
def providerEnd :=
  literal r#"],"tools":"# ++ (config []).tools ++
  literal r#","tool_choice":"auto","parallel_tool_calls":false,"reasoning":{"effort":"low"},"store":false,"stream":false,"include":["reasoning.encrypted_content"],"max_output_tokens":4096}"#

inductive Mode
  | first
  | awaiting
  | next (owed : List Item)
  | done
  | stop
  deriving DecidableEq

structure State where
  mode : Mode
  turns : Nat
  projection : Bytes
  provider : Bytes
  seen : List Bytes

def initial : State := ⟨.first,0,[],[],[]⟩

def finished (h : State) : Bool := decide (h.mode = .done)

def close (h : State) : State × Bytes := ({ h with mode := .stop },[])

def callLead (c : Call) : Bytes :=
  literal r#",{"type":"function_call","call_id":"# ++ quoted c.id ++
  literal r#","name":"# ++ quoted (literal c.tool.name) ++
  literal r#","arguments":"# ++ quoted c.args ++ literal "}"

def outputLead (id : Bytes) : Bytes :=
  literal r#",{"type":"function_call_output","call_id":"# ++ quoted id ++ literal r#","output":"#

def addition : Record → Bytes
  | .message _ => []
  | .call c out => outputLead c.id ++ quoted out.body ++ literal "}"

def matchOne : Item → Bytes → Option (Record × Bytes)
  | .message b, input => (eat input (Record.message b).json).map (.message b,·)
  | .call c, input => do
    let rest ← eat input (callLead c ++ outputLead c.id)
    let (b,tail) ← field resultMax true rest
    let last ← eat tail (literal "}")
    return (.call c ⟨0x80,b⟩,last)

def matchAll : List Item → Bytes → Option (List Record × Bytes)
  | [], input => some ([],input)
  | x :: xs, input => do
    let (r,tail) ← matchOne x input
    let (rs,last) ← matchAll xs tail
    return (r::rs,last)

def splitQuery (h : State) (input : Bytes) : Option (Bytes × Bytes) :=
  match h.mode with
  | .first => do
    let rest ← eat input firstBytes
    let (task,tail) ← field requestMax false rest
    let last ← eat tail (literal "}]}")
    guard (last = controllerEnd)
    let start := firstBytes ++ quoted task ++ literal "}]}"
    return (start,start)
  | .next owed => do
    let rest ← eat input h.projection
    let (rs,last) ← matchAll owed rest
    guard (last = controllerEnd)
    return (h.projection ++ rs.flatMap Record.json,h.provider ++ rs.flatMap addition)
  | _ => none

def check (h : State) (query : Bytes) : State × Bytes :=
  if fits requestMax query.length ∧ text query = true then
    match splitQuery h query with
    | some (proj,bytes) =>
      let wire := bytes ++ providerEnd
      if wire.length ≤ 4 * replyMax then
        (⟨.awaiting,h.turns+1,proj,bytes,h.seen⟩,wire)
      else close h
    | none => close h
  else close h

def remember (seen : List Bytes) (id : Bytes) : Option (List Bytes) :=
  if fits idMax id.length ∧ seen.length < callCapacity ∧ id ∉ seen ∧ id.all idChar = true
  then some (seen ++ [id]) else none

def inspect : List Item → List Bytes → Option (List Bytes)
  | [], seen => some seen
  | .message b :: items, seen =>
    if fits replyMax b.length ∧ text b = true then inspect items seen else none
  | .call c :: items, seen => do
    let more ← remember seen c.id
    guard (fits argsMax c.args.length ∧ text c.args = true)
    inspect items more

abbrev Decoder := Bytes → Bytes × Bytes

def deliver (h : State) (batch fragment : Bytes) : State × Bytes :=
  if fits replyMax batch.length then
    match readItems batch with
    | some items =>
      match inspect items h.seen with
      | some fresh =>
        if (commands items).isEmpty then
          ({ h with mode := .done, seen := fresh },batch)
        else if fragment ≠ [] ∧
            h.provider.length + 1 + fragment.length ≤ 4 * replyMax then
          ({ h with mode := .next items, seen := fresh, provider := h.provider ++ 44 :: fragment },
           batch)
        else close h
      | none => close h
    | none => close h
  else close h

def reply (decodeRaw : Decoder) (h : State) (raw : Bytes) : State × Bytes :=
  if h.mode = .awaiting ∧ fits (4*replyMax) raw.length then
    deliver h (decodeRaw raw).1 (decodeRaw raw).2
  else close h

def projected (j : Settings) (s : Book) := j.cfg.start ++ s.history.flatMap Record.json

structure Live (j : Settings) (s : Book) (h : State) (items : List Item) : Prop where
  projection : h.projection = projected j s
  provider : Segment h.provider (opening j.cfg ++ restTokens s.past)
  seen : h.seen = prior s.history ++ ids items
  once : h.seen.Nodup
  valid : items.all Item.valid = true

structure Bound (j : Settings) (s : Book) (h : State) : Prop where
  turns : h.turns = s.log.length
  phase : match h.mode with
    | .first => s = emptyBook ∧ h.seen = []
    | .awaiting => (∃ p, s.phase = .reading p) ∧ Live j s h []
    | .next xs => s.phase = .ready xs ∧ Live j s h xs
    | .done => s.phase = .done
    | .stop => False

end JobChannel.HTTPS.Agent.ServiceElf.History
