import Harness.Proofs.Controller.ToolTrace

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
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent : Bytes}

structure Issued (img : ByteArray) (s w : X86.State σ) (n turn idx : Nat)
    (unused : List Signal) (back : Bool) (c : Harness.Traffic.Channel) (sent : Bytes)
    (out : Harness.Transfer) : Prop where
  queue : Outbox.Ready (sent ++ out.sent) c
  rest : unused.map Signal.outcome = out.rest
  control : match out.status with
    | .waiting => back = false ∧ ∃ a x d raw, Request a .command x w d raw
    | .failed => back = true ∧ ∃ t, Exit img w t 2
    | .complete => back = true ∧ ∃ t, Travel w t ∧ ReadStart img s t n turn idx

theorem Delivery.issued (h : Delivery img s a n turn idx x left right stop outcome)
    (ready : Outbox.Ready (sent ++ (left ++ stop.sent)) c) :
    Issued img s stop.state n turn idx stop.unused stop.returned c sent outcome := by
  rw [h.sent] at ready
  refine ⟨ready,h.rest,?_⟩
  have fin := h.endState
  cases status : outcome.status <;> rw [status] at fin
  · exact fin
  · exact fin
  · exact ⟨fin.1,_,_,_,_,fin.2⟩

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem toolPipe (p : At img s 0x2c0 driveSP) (f : Program img ed) (old : Saved s origin)
    (q : Index s n turn idx) (h : Entry s idx pos seen (.call call))
    (trace : ToolTrace s signals w unused back c c') (ready : Outbox.Ready sent c) :
    Issued img s w n turn idx unused back c' sent
      (Harness.send call.frame (signals.map Signal.outcome)) := by
  obtain ⟨a,x,left,right,d,raw,run,ok⟩ := trace.extract p f q h ready
  exact (commandSend p f old q h run).issued ok

end Dispatch

end JobChannel.Controller
