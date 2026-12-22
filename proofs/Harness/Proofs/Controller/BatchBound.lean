import Harness.Proofs.Controller.ResultPipe
import Harness.Spec.Channel.Harness.Prefixes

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
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}

def commandBytes (calls : List Harness.Call) : Bytes := calls.flatMap fun c => c.frame.bytes

def rowBytes (r : Harness.Record) := commandBytes r.item.asCall.toList

def served (items : List Harness.Item) (results : Bytes) :=
  commandBytes (Harness.serve items results).sent

def BatchBound (img : ByteArray) (ed : Edition) (cfg : Harness.Config) (origin : X86.State σ)
    (keys : List Bytes) (n turn : Nat) (d : Bytes) (last : Ports)
    (requests commands net : Bytes) (work : Harness.Work) : Prop :=
  Bound last requests (commands ++ commandBytes work.sent) ∨
    ∃ records rest t q, work = .finished records rest ∧
      Progress img ed cfg origin t keys n turn n (d ++ records.flatMap Harness.Record.json) [] ∧
      Synced q requests (commands ++ commandBytes work.sent) net rest ∧ Trace last t q

variable {work : Harness.Work}

omit [Bindings] in
theorem beginsWithCall (call : Harness.Call) (items : List Harness.Item) (results : Bytes) :
    call.frame.bytes <+: served (.call call :: items) results := by
  unfold served
  rw [Harness.serve]
  cases Harness.parse .result results with
  | got frame tail =>
    dsimp only
    split
    · rw [Harness.Work.sent_push]
      exact List.prefix_append ..
    · exact List.prefix_append ..
  | partialFrame | invalid => exact List.prefix_append ..

theorem BatchBound.push (record : Harness.Record)
    (h : BatchBound img ed cfg origin keys n turn (d ++ record.json) last requests
      (commands ++ rowBytes record) net work) :
    BatchBound img ed cfg origin keys n turn d last requests commands net (work.push record) := by
  have eq : commands ++ commandBytes (work.push record).sent =
      (commands ++ rowBytes record) ++ commandBytes work.sent := by
    rw [Harness.Work.sent_push]
    simp only [rowBytes,commandBytes,List.flatMap_append,List.append_assoc]
  unfold BatchBound
  rw [eq]
  rcases h with early | ⟨records,rest,t,q,rfl,progress,ready,trace⟩
  · exact .inl early
  refine .inr ⟨record :: records,rest,t,q,rfl,?_,ready,trace⟩
  rw [List.flatMap_cons,← List.append_assoc]
  exact progress

theorem BatchBound.cut (early : Bound last requests (commands ++ call.frame.bytes)) :
    BatchBound img ed cfg origin keys n turn d last requests commands net
      (Harness.serve (.call call :: items) results) := by
  exact .inl (early.grow List.prefix_rfl
    ((List.prefix_append_right_inj _).mpr (beginsWithCall call items results)))

end Dispatch

end JobChannel.Controller
