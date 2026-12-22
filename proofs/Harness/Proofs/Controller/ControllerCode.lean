import Harness.Proofs.Controller.RoundReply
import Harness.Spec.Channel.Harness.Authorization
import Harness.Spec.Channel.Harness.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior : Bytes}
  {todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent input consumed rest : Bytes}
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}
variable {history additions : List Harness.Record} {fuel : Nat} {outputs₀ : List Harness.Output}
  {plan : Harness.Plan} {calls : List Harness.Call}

structure ControllerCode (img : ByteArray) (ed : Edition) : Prop where
  main : Text img ed
  driver : Driver img ed
  parser : parseCode.found img
  utf : utfCode.found img

omit [Bindings] in
theorem ControllerCode.program (f : ControllerCode img ed) : Program img ed :=
  ⟨f.driver,f.main.transfer⟩

structure Rejected (img : ByteArray) (s t : X86.State σ) : Prop where
  checked : Parsing.CheckedRun s t
  returned : Parsing.Returned img s t 1
  change : Binary.Change s t seenAddr.toNat entrySP.toNat

def RejectsMalformed (img : ByteArray) (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] : Prop :=
  ∀ {s a : X86.State σ} {d data : Bytes} {keys : List Bytes}, ParserEntry img s a d data →
    Known a keys → keys.Nodup → keys.length + 8 ≤ 4096 →
    Harness.validate keys data = none → ∃ t, Rejected img a t

omit [DataModel σ] [MemoryModel σ] in
theorem parserTravel (run : Parsing.Run s t) : Travel s t := by
  induction run with
  | nil => exact .nil _
  | @cons x y z m st _ ih =>
    have ok : Ordinary x := by
      cases m with
      | inl h => exact PureCode.span (code := parseCode) _ h.1 h.2
      | inr h => exact PureCode.span (code := utfCode) _ h.1 h.2
    exact .cons ok st ih

omit [DataModel σ] in
theorem parserChecked (run : Parsing.CheckedRun s t) : CheckedTravel s t := by
  induction run with
  | nil => exact .nil _
  | @cons x y z m st _ ih =>
    have ok : Ordinary x := by
      cases m with
      | inl h => exact PureCode.span (code := parseCode) _ h.1 h.2
      | inr h => exact PureCode.span (code := utfCode) _ h.1 h.2
    exact .cons ok st ih

variable [StackModel σ]

theorem Rejected.exit (refused : Rejected img a t) (p : Awaiting img ed cfg origin s keys turn d)
    (entry : ParserEntry img s a d data) (f : Driver img ed) :
    ∃ u, Exit img a u 1 := by
  have post := refused.returned
  have here : At img t 0x1c6 driveSP :=
    ⟨post.point,entry.space.move refused.change,post.sp⟩
  have saved : Saved t origin :=
    Upper.move (Upper.move p.context.saved entry.change (by decide)) refused.change (by decide)
  obtain ⟨b,pb,eb,fb⟩ := at1c6 (here.start f.writers.drive)
  obtain ⟨c,pc,ec⟩ := at1c9 pb
  rw [fb,dword,post.result] at pc
  have path := here.same pc (ec.trans eb)
  obtain ⟨u,h⟩ := earlyExit (rc := 1) path.last f (saved.move path.delta)
    (by rw [dword,ec,eb,post.result]; rfl)
  exact ⟨u,h.prepend ((parserChecked refused.checked).join path.route)⟩

end Dispatch

end JobChannel.Controller
