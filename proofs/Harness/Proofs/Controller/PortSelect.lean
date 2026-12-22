import Harness.Proofs.Controller.Ports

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

theorem Trace.request (trace : Trace last s q)
    (path : Travel s a) (ip : a.RIP = pcAt 0xb00) (fd : dword a 7 = word32 1) :
    q = last ∨ ∃ w unused back c,
      Outbox.Flush a .request .request a q.schedule w unused back q.request c ∧
      Tail last w {q with request := c, schedule := unused} back := by
  rcases trace.uncons path ip with done_ | ⟨w,mid,back,cycle,h⟩
  · exact .inl done_
  right
  cases cycle with
  | request _ e => exact ⟨_,_,_,_,e,h⟩
  | reply val => rw [fd] at val; contradiction
  | command val => rw [fd] at val; contradiction
  | result val => rw [fd] at val; contradiction

theorem Trace.reply (trace : Trace last s q)
    (path : Travel s a) (ip : a.RIP = pcAt 0xb00) (fd : dword a 7 = word32 0) :
    q = last ∨ ∃ w unused back c,
      Inbox.Pull a .reply .reply a q.schedule w unused back q.reply c ∧
      Tail last w {q with reply := c, schedule := unused} back := by
  rcases trace.uncons path ip with done_ | ⟨w,mid,back,cycle,h⟩
  · exact .inl done_
  right
  cases cycle with
  | request val => rw [fd] at val; contradiction
  | reply _ e => exact ⟨_,_,_,_,e,h⟩
  | command val => rw [fd] at val; contradiction
  | result val => rw [fd] at val; contradiction

theorem Trace.command (trace : Trace last s q)
    (path : Travel s a) (ip : a.RIP = pcAt 0xb00) (fd : dword a 7 = word32 3) :
    q = last ∨ ∃ w unused back c,
      Outbox.Flush a .command .command a q.schedule w unused back q.command c ∧
      Tail last w {q with command := c, schedule := unused} back := by
  rcases trace.uncons path ip with done_ | ⟨w,mid,back,cycle,h⟩
  · exact .inl done_
  right
  cases cycle with
  | request val => rw [fd] at val; contradiction
  | reply val => rw [fd] at val; contradiction
  | command _ e => exact ⟨_,_,_,_,e,h⟩
  | result val => rw [fd] at val; contradiction

theorem Trace.result (trace : Trace last s q)
    (path : Travel s a) (ip : a.RIP = pcAt 0xb00) (fd : dword a 7 = word32 2) :
    q = last ∨ ∃ w unused back c,
      Inbox.Pull a .result .result a q.schedule w unused back q.result c ∧
      Tail last w {q with result := c, schedule := unused} back := by
  rcases trace.uncons path ip with done_ | ⟨w,mid,back,cycle,h⟩
  · exact .inl done_
  right
  cases cycle with
  | request val => rw [fd] at val; contradiction
  | reply val => rw [fd] at val; contradiction
  | command val => rw [fd] at val; contradiction
  | result _ e => exact ⟨_,_,_,_,e,h⟩

end Dispatch

end JobChannel.Controller
