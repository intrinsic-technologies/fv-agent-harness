import Harness.Proofs.ServiceHttpField
import Harness.Proofs.ServiceHttpStatus

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Environment)

abbrev HeaderParser := List Bytes → Option (Mode × Input)

def blankAnswer (h : Fields) (ys : Bytes) (k : Nat) (more : List Bytes) :=
  if h.json then h.framing.map fun m => (m, (⟨ys,more,k⟩ : Input)) else none

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n k i fuel count : Nat} {h : Fields}
    {xs ys line : Bytes} {bs ds : List Bytes} {env : Environment σ} {f g : HeaderParser}

structure BlankLine (s : X86.State σ) (h : Fields) (ys : Bytes) (k : Nat) : Prop where
  slots : FieldSlots s h
  valid : ValidFields h
  ahead : ReadAhead s ys
  counter : metaCount s = k
  bound : k ≤ 65536

omit [Bindings] in
theorem headerContinue (read : Matches getLine xs k bs (some line) ys count)
    (ne : line ≠ []) (fuel : Nat) (h : Fields) (more : List Bytes) :
    headers (fuel+1) h ⟨xs,bs ++ more,k⟩ =
      (nextFields h line).bind fun h' => headers fuel h' ⟨ys,more,count⟩ := by
  rw [headers,read]
  simp only [Option.map_some,ite_eq_right ne,nextFields]
  cases splitField line with
  | none => rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    simp only [Option.bind_some]
    cases field h a b <;> rfl

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
