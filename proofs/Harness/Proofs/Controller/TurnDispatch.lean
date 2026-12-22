import Harness.Proofs.Controller.TurnWork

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

theorem Trace.processBatch (trace : Trace last a q) (synced : Synced q requests commands rest results)
    (p : Awaiting img ed cfg origin s (Harness.prior history) turn (transcript cfg history))
    (b : Budget cfg turn fuel history) (code : ControllerCode img ed)
    (entry : ParserEntry img s a (transcript cfg history) data)
    (known : Known a (Harness.prior history))
    (got : Harness.parse .reply net = .got (.reply data) rest)
    (valid : Harness.validate (Harness.prior history) data = some items)
    (next : Covers img ed cfg origin last turn) :
    PlanBound last requests commands (Harness.afterReply cfg history turn net results
      (Harness.core cfg turn)) := by
  obtain ⟨ok,rfl⟩ := Harness.validate_exact valid
  obtain ⟨t,post⟩ := Parsing.parse entry code.parser code.utf known ok (b.table ok)
  have run := trace.after (parserTravel post.run)
  obtain ⟨u,gate⟩ := afterParse code.driver p.listening p.round b.available.1
    p.context.saved p.context.prompt p.context.constants entry post
  have outcome := gate.outcome (records := history) p.context.prompt.lastLen
  unfold Outcome at outcome
  rw [Harness.afterReply,got]
  simp only [Harness.Frame.reply,show ¬ (0x11 : UInt8) = 0x12 by decide,↓reduceIte,valid]
  by_cases empty : (Harness.commands items).isEmpty = true
  · rw [ite_eq_left empty] at outcome ⊢
    exact PlanBound.receipt (run.endAt outcome ▸ synced.bound) _
  rw [ite_eq_right empty] at outcome ⊢
  by_cases ready : Harness.readyFor cfg history turn items
  · rw [ite_eq_left ready] at outcome ⊢
    obtain ⟨admit_,rows,ctx⟩ := outcome
    obtain ⟨limit,fit⟩ := (agrees cfg history p.context.prompt.lastLen).mp ready
    have start := Progress.start admit_ rows ctx fit
    have work := (run.after admit_.flow.route).batch synced start code.program code.utf
    exact work.continueWith b limit ok code next
  · rw [ite_eq_right ready] at outcome ⊢
    exact PlanBound.receipt (run.endAt outcome ▸ synced.bound) _

end Dispatch

end JobChannel.Controller
