import Harness.Proofs.Controller.PortState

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

def AfterCommand (img : ByteArray) (s : X86.State σ) (n turn idx : Nat) (last : Ports)
    (requests commands net results : Bytes) : Prop :=
  Bound last requests commands ∨
    ∃ t q, ReadStart img s t n turn idx ∧ Synced q requests commands net results ∧ Trace last t q

theorem Issued.after (h : Issued img s w n turn idx unused back c commands
    (Harness.send call.frame (signals.map Signal.outcome)))
    (current : Synced q requests commands net results)
    (k : Tail last w {q with command := c, schedule := unused} back) :
    AfterCommand img s n turn idx last requests (commands ++ call.frame.bytes) net results := by
  have part := Harness.send_partition call.frame (signals.map Signal.outcome)
  have bounded : Bound {q with command := c, schedule := unused}
      requests (commands ++ call.frame.bytes) :=
    ⟨current.bound.request,⟨_,h.queue,⟨_,by rw [List.append_assoc,part.1]⟩⟩⟩
  have done_ := h.control
  cases status : (Harness.send call.frame (signals.map Signal.outcome)).status <;> rw [status] at done_
  · obtain ⟨back,t,go,start⟩ := done_
    have full := h.queue
    rw [part.2 status] at full
    exact .inr ⟨t,{q with command := c, schedule := unused},start,
      ⟨current.request,full,current.reply,current.result⟩,(k.more back).after go⟩
  · obtain ⟨back,t,exit⟩ := done_
    exact .inl ((k.more back).endAt exit ▸ bounded)
  · exact .inl (k.wait done_.1 ▸ bounded)

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem Trace.issue (trace : Trace last s q) (current : Synced q requests commands net results)
    (p : At img s 0x2c0 driveSP) (f : Program img ed) (old : Saved s origin)
    (index : Index s n turn idx) (row : Entry s idx pos seen (.call call)) :
    AfterCommand img s n turn idx last requests (commands ++ call.frame.bytes) net results := by
  obtain ⟨u,a,offer,qu,selected⟩ := firstOffer p f index row
  rcases trace.command offer.route offer.inv.enter.rip offer.inv.args.fd with
    rfl | ⟨w,rs,back,c,e,k⟩
  · exact .inl (current.bound.more _)
  by_cases zero : back = true ∧ gpr w 0 = 0
  · obtain ⟨rfl,ok⟩ := zero
    obtain ⟨sent,pending,session,ready⟩ := offer.account e current.command
    have agree := offer.inv.admits session
    have complete := (zeroIff agree).mp ⟨rfl,ok⟩
    have ret := agree.endState
    rw [complete] at ret
    have resumed := offer.afterWrite session ret.2
    obtain ⟨v,b,args,_,_⟩ := argumentOffer resumed.point f (resumed.index qu)
      (resumed.command selected) resumed.rc
    rcases (k.more rfl).command args.route args.inv.enter.rip args.inv.args.fd with
      rfl | ⟨w',rs',back',c',e',k'⟩
    · have bytes := agree.sent
      change sent = _ at bytes
      rw [List.nil_append,(Harness.transfer_prefix ..).2 complete] at bytes
      rw [bytes] at ready
      exact .inl ⟨current.bound.request,⟨_,ready,⟨call.args,by rw [List.append_assoc]; rfl⟩⟩⟩
    · have run := toolPipe p f old index row
        (.body offer.boundary e ok args.boundary e') current.command
      exact run.after current k'
  · have run := toolPipe p f old index row (.header offer.boundary e zero) current.command
    exact run.after current k

end Dispatch

end JobChannel.Controller
