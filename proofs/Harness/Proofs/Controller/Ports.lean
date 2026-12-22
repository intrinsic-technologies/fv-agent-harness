import Harness.Proofs.Controller.ResultFinish
import Harness.Proofs.Controller.ToolPipe
import Harness.Proofs.Controller.PullThrough
import Harness.Proofs.Controller.PlanReady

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
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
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

structure Ports where
  request : Harness.Traffic.Channel
  reply : Harness.Traffic.Channel
  command : Harness.Traffic.Channel
  result : Harness.Traffic.Channel
  schedule : List Signal

def Ports.initial (net results : Bytes) (rs : List Signal) : Ports :=
  ⟨Harness.Traffic.start [],Harness.Traffic.start net,Harness.Traffic.start [],
   Harness.Traffic.start results,rs⟩

inductive Cycle (a : X86.State σ) (q : Ports) : X86.State σ → Ports → Bool → Prop where
  | request {w : X86.State σ} {unused : List Signal} {back : Bool} {c : Harness.Traffic.Channel}
      (fd : dword a 7 = 1)
      (run : Outbox.Flush a .request .request a q.schedule w unused back q.request c) :
      Cycle a q w {q with request := c, schedule := unused} back
  | reply {w : X86.State σ} {unused : List Signal} {back : Bool} {c : Harness.Traffic.Channel}
      (fd : dword a 7 = 0)
      (run : Inbox.Pull a .reply .reply a q.schedule w unused back q.reply c) :
      Cycle a q w {q with reply := c, schedule := unused} back
  | command {w : X86.State σ} {unused : List Signal} {back : Bool} {c : Harness.Traffic.Channel}
      (fd : dword a 7 = 3)
      (run : Outbox.Flush a .command .command a q.schedule w unused back q.command c) :
      Cycle a q w {q with command := c, schedule := unused} back
  | result {w : X86.State σ} {unused : List Signal} {back : Bool} {c : Harness.Traffic.Channel}
      (fd : dword a 7 = 2)
      (run : Inbox.Pull a .result .result a q.schedule w unused back q.result c) :
      Cycle a q w {q with result := c, schedule := unused} back

inductive Trace (last : Ports) : X86.State σ → Ports → Prop where
  | nil (s : X86.State σ) : Trace last s last
  | step {s a w : X86.State σ} {q q' : Ports} {back : Bool}
      (toCall : Travel s a) (entry : a.RIP = pcAt 0xb00) (run : Cycle a q w q' back)
      (more : back = true → Trace last w q') (wait : back = false → q' = last) :
      Trace last s q

variable {q q' last : Ports}

structure Tail (last : Ports) (s : X86.State σ) (q : Ports) (back : Bool) : Prop where
  more : back = true → Trace last s q
  wait : back = false → q = last

omit [MemoryModel σ] [DataModel σ] in

theorem dropTravel (go : Travel s t) (stop : Travel s a) (out : ¬ Ordinary a) : Travel t a := by
  induction go with
  | nil => exact stop
  | cons h step _ ih =>
    cases stop with
    | nil => exact (out h).elim
    | cons _ other tail =>
      cases CoreTransfer.deterministic step other
      exact ih tail

theorem Trace.after (trace : Trace last s q) (go : Travel s t) : Trace last t q := by
  cases trace with
  | nil => exact .nil _
  | step path ip run more wait =>
    exact .step (dropTravel go path (by rw [Ordinary,ip]; decide)) ip run more wait

theorem Trace.uncons (trace : Trace last s q) (path : Travel s a) (pc : a.RIP = pcAt 0xb00) :
    q = last ∨ ∃ w q' back, Cycle a q w q' back ∧ Tail last w q' back := by
  cases trace with
  | nil => exact .inl rfl
  | step go ip run more wait =>
    obtain rfl := path.unique go (by rw [Ordinary,pc]; decide) (by rw [Ordinary,ip]; decide)
    exact .inr ⟨_,_,_,run,more,wait⟩

theorem Trace.endAt (trace : Trace last s q) (exit : Exit img s t rc) : q = last := by
  cases trace with
  | nil => rfl
  | step path ip => exact (exit.noTransfer path ip).elim

end Dispatch

end JobChannel.Controller
