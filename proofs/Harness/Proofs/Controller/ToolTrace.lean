import Harness.Proofs.Controller.CommandSend
import Harness.Proofs.Controller.Flushed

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

inductive ToolTrace (s : X86.State σ) (rs : List Signal) :
    X86.State σ → List Signal → Bool → Harness.Traffic.Channel → Harness.Traffic.Channel → Prop where
  | header {a w : X86.State σ} {unused : List Signal} {back : Bool}
      {c c' : Harness.Traffic.Channel} (path : Boundary s a)
      (run : Outbox.Flush a .command .command a rs w unused back c c')
      (short : ¬(back = true ∧ gpr w 0 = 0)) : ToolTrace s rs w unused back c c'
  | body {a t b w : X86.State σ} {more unused : List Signal} {back : Bool}
      {c c₀ c' : Harness.Traffic.Channel} (path : Boundary s a)
      (first : Outbox.Flush a .command .command a rs t more true c c₀) (ok : gpr t 0 = 0)
      (second : Boundary t b)
      (run : Outbox.Flush b .command .command b more w unused back c₀ c') :
      ToolTrace s rs w unused back c c'

theorem Offer.account (h : Offer img s caller a i j .command x data)
    (e : Outbox.Flush a .command .command a signals w unused back c c')
    (ok : Outbox.Ready sent c) :
    ∃ d raw, Session a .command x a [] data signals ⟨w,d,raw,unused,back⟩ ∧
      Outbox.Ready (sent ++ d) c' :=
  Outbox.account (h.inv.checked signals).plain h.inv.caller rfl e (by rw [List.append_nil]; exact ok)

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem ToolTrace.extract (p : At img s 0x2c0 driveSP) (f : Program img ed) (q : Index s n turn idx)
    (h : Entry s idx pos seen (.call call)) (trace : ToolTrace s signals w unused back c c')
    (ready : Outbox.Ready sent c) :
    ∃ a x left right d raw, CommandTrace s pos call signals a x left right ⟨w,d,raw,unused,back⟩ ∧
      Outbox.Ready (sent ++ (left ++ d)) c' := by
  obtain ⟨t,b,offer,qt,ht⟩ := firstOffer p f q h
  cases trace with
  | header path run short =>
    obtain rfl := offer.only path.route path.outside
    obtain ⟨d,raw,e,ok⟩ := offer.account run ready
    exact ⟨_,_,_,_,d,raw,.header path e short,ok⟩
  | body path first ok second run =>
    obtain rfl := offer.only path.route path.outside
    obtain ⟨pre,rest,e,step⟩ := offer.account first ready
    have agree := offer.inv.admits e
    have done_ := (zeroIff agree).mp ⟨rfl,ok⟩
    have fin := agree.endState
    rw [done_] at fin
    have ret := offer.afterWrite e fin.2
    obtain ⟨u,y,next,_⟩ := argumentOffer ret.point f (ret.index qt) (ret.command ht) ret.rc
    obtain rfl := next.only second.route second.outside
    obtain ⟨d,raw,g,last⟩ := next.account run step
    rw [List.append_assoc] at last
    exact ⟨_,_,_,_,d,raw,.body path e ⟨rfl,ok⟩ second g,last⟩

end Dispatch

end JobChannel.Controller
