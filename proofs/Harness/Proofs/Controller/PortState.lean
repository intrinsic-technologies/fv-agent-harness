import Harness.Proofs.Controller.PortSelect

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

def Incoming (raw : Bytes) (c : Harness.Traffic.Channel) :=
  Harness.Traffic.Valid (c.received ++ raw) c

structure Synced (q : Ports) (requests commands net results : Bytes) : Prop where
  request : Outbox.Ready requests q.request
  command : Outbox.Ready commands q.command
  reply : Incoming net q.reply
  result : Incoming results q.result

def Within (limit : Bytes) (c : Harness.Traffic.Channel) :=
  ∃ sent, Outbox.Ready sent c ∧ sent <+: limit

structure Bound (q : Ports) (requests commands : Bytes) : Prop where
  request : Within requests q.request
  command : Within commands q.command

section
omit [Bindings]

theorem syncedInitial (net results : Bytes) (rs : List Signal) :
    Synced (Ports.initial net results rs) [] [] net results :=
  ⟨Outbox.initial,Outbox.initial,Inbox.initValid _,Inbox.initValid _⟩

theorem Synced.bound (h : Synced q requests commands net results) : Bound q requests commands :=
  ⟨⟨_,h.request,List.prefix_rfl⟩,⟨_,h.command,List.prefix_rfl⟩⟩

theorem Bound.grow (h : Bound q requests commands) (left : requests <+: d) (right : commands <+: data) :
    Bound q d data := by
  obtain ⟨⟨r,a,b⟩,⟨v,u,t⟩⟩ := h
  exact ⟨⟨r,a,b.trans left⟩,⟨v,u,t.trans right⟩⟩

theorem Bound.more (h : Bound q requests commands) (extra : Bytes) :
    Bound q requests (commands ++ extra) :=
  h.grow List.prefix_rfl (List.prefix_append ..)

end

theorem bytesRead {f : Harness.Isolation.Flow} (input : Incoming raw c)
    (e : Intake a pipe f x a [] data signals stop c c') :
    ∃ rest, raw = stop.sent ++ rest ∧ Incoming rest c' := by
  obtain ⟨valid,pos⟩ := e.account input (seen := c.received) (List.append_nil _).symm
  have hit := Inbox.isPrefix valid
  rw [pos,List.prefix_append_right_inj] at hit
  obtain ⟨rest,rfl⟩ := hit
  exact ⟨rest,rfl,by rw [Incoming,pos,List.append_assoc]; exact valid⟩

end Dispatch

end JobChannel.Controller
