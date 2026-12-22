import Harness.Proofs.Controller.TurnDispatch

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

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem turnLoop (code : ControllerCode img ed) (reject : RejectsMalformed img σ)
    (origin : X86.State σ) (last : Ports) (fuel : Nat) :
    Covers img ed cfg origin last fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s q turn h requests commands net results b p ready trace
    rw [b.core p.requestSize]
    apply PlanBound.request
    rcases trace.sendRequest ready p code.main code.driver with early | ⟨w,q₁,wait,first,read⟩
    · exact PlanBound.receipt early _
    rcases read.receiveReply first wait code.main code.driver with
      early | ⟨data,rest,t,q₂,got,entry,known,second,run⟩
    · exact PlanBound.receipt early _
    cases valid : Harness.validate (Harness.prior h) data with
    | some items => exact run.processBatch second wait b code entry known got valid (ih _ b.less)
    | none =>
      obtain ⟨_,bad⟩ := reject entry known b.distinct b.available.2 valid
      obtain ⟨_,exit⟩ := bad.exit wait entry code.driver
      exact PlanBound.receipt (run.endAt exit ▸ second.bound) _

end Dispatch

end JobChannel.Controller
