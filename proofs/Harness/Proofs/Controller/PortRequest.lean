import Harness.Proofs.Controller.RoundSend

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

variable [Separate σ]

theorem Trace.putRequest (trace : Trace last s q)
    (current : Synced q requests commands net results)
    (go : Controller.Dispatch img s t a i j [] .request x data)
    (space : Storage s) (sp : stackPtr s = driveSP)
    (fail : ∀ {w : X86.State σ}, Resumed img s w j 2 → ∃ u, Exit img w u 2)
    (inside : internal (pcAt i).toNat := by decide) :
    Bound last (requests ++ data) commands ∨
      ∃ w q', Synced q' (requests ++ data) commands net results ∧
        Resumed img s w j 0 ∧ Trace last w q' := by
  have inv := go.invocation
  have offer : Offer img s t a i j .request x data :=
    ⟨⟨inv.start.toPlaced,space.move (Scratch.still go.setup.mem).change,
      go.same.trans sp⟩,(CheckedTravel.path go.setup.encoded).join
        (CheckedTravel.step inv.start.rip inv.call.checked inside),.still go.setup.mem,inv⟩
  rcases trace.request offer.route inv.enter.rip inv.args.fd with rfl | ⟨w,rs,back,c,e,k⟩
  · exact .inl (current.bound.grow (List.prefix_append ..) List.prefix_rfl)
  have initial : Outbox.Ready (requests ++ []) q.request := by
    rw [List.append_nil]; exact current.request
  obtain ⟨sent,pending,session,ok⟩ := Outbox.account (inv.checked q.schedule).plain
    inv.caller rfl e initial
  let q' := {q with request := c, schedule := rs}
  have resume : ∀ {rc : Word}, CoreTransfer.Returned a w rc → Resumed img s w j rc := by
    intro rc ret
    have h := offer.resume session ret (by intro bad; contradiction)
    exact ⟨h.point,offer.memory.join h.scratch,thenKept go.kept h.kept,
      by rw [h.offset,go.setup.mem],h.rc⟩
  have agree := inv.admits session
  have bytes := agree.sent
  change sent = _ at bytes
  rw [List.nil_append] at bytes
  rw [bytes] at ok
  have bounded : Bound q' (requests ++ data) commands :=
    ⟨⟨_,ok,(List.prefix_append_right_inj _).mpr (Harness.transfer_prefix ..).1⟩,current.bound.command⟩
  have fin := agree.endState
  cases status : (Harness.transfer data (q.schedule.map Signal.outcome)).status <;>
    rw [status] at fin
  · rw [(Harness.transfer_prefix ..).2 status] at ok
    exact .inr ⟨w,q',⟨ok,current.command,current.reply,current.result⟩,resume fin.2,k.more fin.1⟩
  · obtain ⟨_,exit⟩ := fail (resume fin.2)
    exact .inl (by rw [← (k.more fin.1).endAt exit]; exact bounded)
  · exact .inl (by rw [← k.wait fin.1]; exact bounded)

end Dispatch

end JobChannel.Controller
