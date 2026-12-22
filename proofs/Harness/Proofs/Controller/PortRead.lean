import Harness.Proofs.Controller.PortCommand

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

theorem readSession {f : Harness.Isolation.Flow}
    (inv : Invocation img caller a i j [] pipe x data)
    (sp : stackPtr caller = driveSP) (read : pipe.writes = false)
    (hi : x.toNat + data.length ≤ (driveSP - 16).toNat)
    (source : Incoming input c) (ahead : Inbox.ReadAhead input [] data)
    (run : Inbox.Pull a pipe f a signals w unused back c c') :
    ∃ d raw rest, Session a pipe x a [] data signals ⟨w,d,raw,unused,back⟩ ∧
      input = d ++ rest ∧ Incoming rest c' := by
  have fits : Inbox.Fits a x (([] : Bytes).length+data.length) := by
    refine ⟨?_,?_⟩
    · rw [inv.call.sp,pushAddr,sp]
    · simpa only [List.length_nil,Nat.zero_add] using hi
  have guess : Inbox.ReadAhead (c.received ++ input) (c.received ++ []) data := by
    obtain ⟨pad,good⟩ := ahead
    refine ⟨pad,?_⟩
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.prefix_append_right_inj]
      using good
  obtain ⟨d,raw,e⟩ := Inbox.account (inv.checked signals).plain inv.caller read fits run
    source (List.append_nil _).symm guess
  obtain ⟨rest,eq,ok⟩ := bytesRead source e
  exact ⟨d,raw,rest,e.session,eq,ok⟩

variable [Separate σ]

theorem Trace.takeResult (trace : Trace last s q) (current : Synced q requests commands net results)
    (offer : Offer img s caller a i j .result x data) (old : Saved caller origin)
    (range : resultAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd)
    (ahead : Inbox.ReadAhead results [] data)
    (fail : ∀ {w : X86.State σ}, At img w j driveSP → Saved w origin → gpr w 0 = 2 →
      ∃ t, Exit img w t 2) :
    Bound last requests commands ∨
      ∃ w q' rest, results = data ++ rest ∧ Synced q' requests commands net rest ∧
        Resumed img caller w j 0 ∧ Resident w.external x data ∧ Trace last w q' := by
  rcases trace.result offer.route offer.inv.enter.rip offer.inv.args.fd with
    rfl | ⟨w,rs,back,c,e,k⟩
  · exact .inl current.bound
  have low : x.toNat + data.length ≤ (driveSP - 16).toNat := Nat.le_trans range.2 (by decide)
  obtain ⟨d,raw,rest,run,eq,ok⟩ := readSession offer.inv offer.atCall.depth rfl low
    current.result ahead e
  have agree := offer.inv.admits run
  have fin := agree.endState
  let q' := {q with result := c, schedule := rs}
  have ready : Synced q' requests commands net rest :=
    ⟨current.request,current.command,current.reply,ok⟩
  cases status : (Harness.transfer data (q.schedule.map Signal.outcome)).status <;>
    rw [status] at fin
  · have bytes := agree.bytes
    have sent := agree.sent
    change d = _ at sent
    rw [List.nil_append,(Harness.transfer_prefix ..).2 status] at sent
    subst d
    exact .inr ⟨w,q',rest,eq,ready,offer.resume run fin.2 (fun _ => range),bytes,k.more fin.1⟩
  · have ret := offer.resume run fin.2 (fun _ => range)
    obtain ⟨t,exit⟩ := fail ret.point (ret.scratch.saved old) ret.rc
    exact .inl (by rw [← (k.more fin.1).endAt exit]; exact ready.bound)
  · exact .inl (by rw [← k.wait fin.1]; exact ready.bound)

end Dispatch

end JobChannel.Controller
