import Harness.Proofs.ServiceDecodeProjectLocal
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
variable {tab : Table} {f : Fields.Index}

abbrev rootModel := (Controller.owner .primeCounting).model

omit [Bindings] in
theorem completedPin : Fields.CName 0x2700c (literal "completed") := by decide +kernel
omit [Bindings] in
theorem responsePin : Fields.CName 0x274cb (literal "response") := by decide +kernel
omit [Bindings] in
theorem modelPin : Fields.CName 0x2711c rootModel := by decide +kernel

def LiveSpans (m : σ) (tab : Table) (raw : Bytes) (chunks : List Bytes) : Prop :=
  ∀ a items, 0 < a → a < tab.limit → project tab rootModel = some (a,items) →
    Chain m raw (tab.row a).next (a+1) true 0 chunks

theorem LiveSpans.move (h : LiveSpans m tab raw chunks) (data : Contains m tab)
    (ch : Changed m m' P) (away : TableAway P) : LiveSpans m' tab raw chunks :=
  fun a items pos live ht => (h a items pos live ht).transport (data.link a pos live).bound ch
    (fun j lo hi => away j lo (by omega))

def RootKept (t u : X86.State σ) : Prop := ∀ j ∈ ([3,4,5,12,13,14] : List Reg), gpr u j = gpr t j

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
