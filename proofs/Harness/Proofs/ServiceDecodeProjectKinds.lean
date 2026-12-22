import Harness.Proofs.ServiceDecodeProjectFields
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}
variable {next : List Bytes} {out : List Item} {addr : Nat} {expected : Bytes}

variable [Separate σ] [StackModel σ]

omit [Separate σ] [StackModel σ] [Bindings] in
theorem kindCallName : Fields.CName 0x27778 (literal "function_call") := by decide +kernel

omit [Separate σ] [StackModel σ] [Bindings] in
theorem kindMessageName : Fields.CName 0x2752f (literal "message") := by decide +kernel

omit [Separate σ] [StackModel σ] [Bindings] in
theorem kindReasoningName : Fields.CName 0x27392 (literal "reasoning") := by decide +kernel

omit [Separate σ] [StackModel σ] [Bindings] in
theorem assistantRoleName : Fields.CName 0x276e3 (literal "assistant") := by decide +kernel

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
