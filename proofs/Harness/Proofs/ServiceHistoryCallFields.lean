import Harness.Proofs.ServiceHistoryCallId

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {cmd : Call} {id : Bytes} {tool : Tool}

def idField (id : Bytes) := callKey ++ quoted id
def nameField (t : Tool) := nameKey ++ literal t.name ++ argsKey
def argField (bs : Bytes) := quoted bs ++ brace

omit [Bindings] in
theorem leadFields (cmd : Call) :
    callLead cmd = idField cmd.id ++ nameField cmd.tool ++ argField cmd.args := by
  have name (t : Tool) :
      literal r#","name":"# ++ quoted (literal t.name) ++ literal r#","arguments":"# = nameField t := by
    cases t <;> decide +kernel
  simp only [callLead,idField,argField,←name,List.append_assoc,callKey,brace]

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
