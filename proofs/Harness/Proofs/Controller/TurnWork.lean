import Harness.Proofs.Controller.TurnBudget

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

def afterWork (cfg : Harness.Config) (fuel : Nat) (history : List Harness.Record)
    (items : List Harness.Item) (net : Bytes) : Harness.Work → Harness.Plan
  | .stopped rc issued => ⟨Harness.written issued,rc⟩
  | .finished rs rest =>
    (Harness.core cfg fuel (history ++ rs) net rest).prepend (Harness.written (Harness.commands items))

omit [Bindings] in
theorem servedRows (eq : Harness.serve items results = .finished records rest) :
    items = records.map Harness.Record.item := by
  have ok := Harness.serve_agrees items results
  rw [eq] at ok
  exact ok.1

variable [StackModel σ] [Separate σ]

theorem BatchBound.continueWith (h : BatchBound img ed cfg origin
    (Harness.prior history ++ Harness.ids items) items.length turn (transcript cfg history)
    last requests commands net (Harness.serve items results))
    (b : Budget cfg turn fuel history) (limit : 5 ≤ turn)
    (valid : Harness.ValidBatch (Harness.prior history) items)
    (code : ControllerCode img ed) (next : Covers img ed cfg origin last turn) :
    PlanBound last requests commands
      (afterWork cfg turn history items net (Harness.serve items results)) := by
  rcases h with early | ⟨rs,tail,t,u,done_,progress,synced,trace⟩
  · cases status : Harness.serve items results with
    | stopped rc issued =>
      rw [status] at early
      exact PlanBound.cut (cmds := issued) early rc
    | finished rs tail =>
      have order := servedRows status
      rw [status,Harness.Work.sent,← order] at early
      exact (PlanBound.receipt early _).calls
  · have order := servedRows done_
    rw [done_,Harness.Work.sent,← order] at synced
    obtain ⟨y,go,top⟩ := progress.again code.program limit b.available.1
    rw [← transcriptJoin] at top
    have prior : Harness.prior (history ++ rs) = Harness.prior history ++ Harness.ids items := by
      rw [Harness.prior_append,← order]
    rw [← prior] at top
    rw [done_]
    by_cases paid : Harness.requestCost (Harness.request cfg (history ++ rs)) ≤ turn
    · obtain ⟨z,path,send⟩ := top.send code.main b.available.1 paid
      exact (next (b.next valid order paid) send synced (trace.after (go.join path))).calls
    · obtain ⟨z,exit⟩ := top.noSend code.main code.driver limit b.available.1 paid
      exact (PlanBound.receipt ((trace.after go).endAt exit ▸ synced.bound) _).calls

end Dispatch

end JobChannel.Controller
