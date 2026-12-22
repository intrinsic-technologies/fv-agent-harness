import Harness.Spec.Channel.Provider.Unique

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

def get (fs : Members) (name : String) := fs.lookup (literal name)

def string (fs : Members) (name : String) : Option Bytes :=
  match get fs name with
  | some (.str b) => some b
  | _ => none

def array (fs : Members) (name : String) : Option (List Value) :=
  match get fs name with
  | some (.arr vs) => some vs
  | _ => none

def allowed (fs : Members) (names : List String) :=
  fs.all fun kv => (names.map literal).contains kv.1

def optional (fs : Members) (name : String) (check : Value → Bool) :=
  match get fs name with | none => true | some v => check v

def isObject : Value → Bool
  | .obj _ => true
  | _ => false

def isNull : Value → Bool
  | .null => true
  | _ => false

def same (b : Bytes) : Value → Bool
  | .str v => v == b
  | _ => false

def label (allowEmpty := false) : Value → Bool
  | .str v => (allowEmpty || !v.isEmpty) && v.length ≤ replyMax && text v
  | _ => false

def elementsAre (check : Value → Bool) : Value → Bool
  | .arr vs => vs.all check
  | _ => false

def latency : Value → Bool
  | .num b => b == [45,48] || (!b.isEmpty && b.all digitByte)
  | _ => false

def header (fs : Members) (model : Bytes) : Bool :=
  allowed fs ["status","output","error","incomplete_details","object","id","model","usage","latency_ms"] &&
  string fs "status" == some (literal "completed") &&
  optional fs "error" isNull && optional fs "incomplete_details" isNull &&
  optional fs "object" (same (literal "response")) && optional fs "usage" isObject &&
  optional fs "id" (label false) && optional fs "model" (fun v => same model v && label false v) &&
  optional fs "latency_ms" latency

def itemHeader (fs : Members) : Bool :=
  optional fs "status" (same (literal "completed")) && optional fs "id" (label false)

def aside (kind : String) : Value → Bool
  | .obj fs => allowed fs ["type","text"] && string fs "type" == some (literal kind) &&
    (get fs "text").any (label true)
  | _ => false

def reasoning (fs : Members) : Bool :=
  allowed fs ["type","status","id","summary","content","encrypted_content"] &&
  optional fs "summary" (elementsAre (aside "summary_text")) &&
  optional fs "content" (elementsAre (aside "reasoning_text")) &&
  optional fs "encrypted_content" (fun v => isNull v || label false v)

def messageText : Value → Option Bytes
  | .obj fs =>
    if allowed fs ["type","text","annotations","logprobs"] &&
      string fs "type" == some (literal "output_text") &&
      optional fs "annotations" (elementsAre isObject) &&
      optional fs "logprobs" (elementsAre isObject)
    then string fs "text" else none
  | _ => none

def tools : List Tool := [.listDir,.readFile,.writeFile,.stat,.chmod,.rename,.run]

def byName (name : Bytes) : Option Tool :=
  tools.find? fun tool => literal tool.name == name

def fieldsOfCall (fs : Members) : Option Call := do
  let name ← string fs "name"
  let tool ← byName name
  let id ← string fs "call_id"
  let args ← string fs "arguments"
  return ⟨tool,id,args⟩

def rawCall : Value → Option Call
  | .obj fs => if string fs "type" = some (literal "function_call") then fieldsOfCall fs else none
  | _ => none

def projectObject (fs : Members) : Option (List Item) :=
  if !itemHeader fs then none
  else if string fs "type" = some (literal "function_call") then
    if allowed fs ["type","status","id","call_id","name","arguments"] then
      (fieldsOfCall fs).map (fun c => [.call c])
    else none
  else if string fs "type" = some (literal "message") then do
    guard (allowed fs ["type","status","id","role","content"] &&
      string fs "role" == some (literal "assistant"))
    let parts ← array fs "content"
    guard (!parts.isEmpty)
    return (← parts.mapM messageText).map Item.message
  else if string fs "type" = some (literal "reasoning") ∧ reasoning fs = true then some []
  else none

def projectItem : Value → Option (List Item)
  | .obj fs => projectObject fs
  | _ => none

def project (out : List Value) := (out.mapM projectItem).map List.flatten

def normalize (model raw : Bytes) : Option Bytes := do
  guard (fits (4 * replyMax) raw.length)
  let .obj fs ← document raw | none
  guard (header fs model)
  let out ← array fs "output"
  let batch ← project out
  if ValidBatch [] batch then some (serialize batch) else none

end JobChannel.Provider
