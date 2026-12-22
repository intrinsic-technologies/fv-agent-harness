import Harness.Proofs.Controller.ReadKeys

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

theorem Trace.takeReply (trace : Trace last s q)
    (current : Synced q requests commands net results)
    (path : Travel s a) (inv : Invocation img caller a i j [] .reply x data)
    (sp : stackPtr caller = driveSP) (old : Known caller keys)
    (range : replyAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd)
    (ahead : Inbox.ReadAhead net [] data)
    (fail : ∀ z, Session a .reply x a [] data q.schedule z →
      (Harness.transfer data (q.schedule.map Signal.outcome)).status = .failed →
      CoreTransfer.Returned a z.state 2 → ∃ t, Exit img z.state t 2) :
    Bound last requests commands ∨
      ∃ z q' rest, net = data ++ rest ∧ Synced q' requests commands rest results ∧
        Session a .reply x a [] data q.schedule z ∧
        (Harness.transfer data (q.schedule.map Signal.outcome)).status = .complete ∧
        Known z.state keys ∧ Trace last z.state q' := by
  rcases trace.reply path inv.enter.rip inv.args.fd with rfl | ⟨w,rs,back,c,e,k⟩
  · exact .inl current.bound
  have low : x.toNat + data.length ≤ (driveSP - 16).toNat := Nat.le_trans range.2 (by decide)
  obtain ⟨d,raw,rest,run,eq,ok⟩ := readSession inv sp rfl low current.reply ahead e
  have agree := inv.admits run
  have fin := agree.endState
  let q' := {q with reply := c, schedule := rs}
  have ready : Synced q' requests commands rest results :=
    ⟨current.request,current.command,ok,current.result⟩
  cases status : (Harness.transfer data (q.schedule.map Signal.outcome)).status <;>
    rw [status] at fin
  · have sent := agree.sent
    change d = _ at sent
    rw [List.nil_append,(Harness.transfer_prefix ..).2 status] at sent
    subst d
    exact .inr ⟨_,q',rest,eq,ready,run,rfl,replyKeys inv sp range run old,k.more fin.1⟩
  · obtain ⟨_,exit⟩ := fail _ run status fin.2
    exact .inl (by rw [← (k.more fin.1).endAt exit]; exact ready.bound)
  · exact .inl (by rw [← k.wait fin.1]; exact ready.bound)

variable [StackModel σ]

theorem Awaiting.reject (p : Awaiting img ed cfg origin s keys turn d) (f : Driver img ed)
    (c : Compiled.Cursor inputMain t u 0x1b0) (point : Reading img s u 0x1b0)
    (bad : gpr u 13 = v) (status : v = 1 ∨ v = 2) :
    ∃ w, Exit img t w v := by
  obtain ⟨b,go,pb,code,zero,sp,ch⟩ := skipParse f.input p.listening point bad status
  have path := (CheckedTravel.path c.encoded).join (.path go)
  have space := (p.listening.space.move point.delta).move ch
  have here : At img b 0x79 driveSP := ⟨pb.toPlaced,space,sp⟩
  have old : Saved b origin := Upper.move (Upper.move p.context.saved point.delta (by decide))
    ch (by decide)
  obtain ⟨w,h⟩ := finish (rc := v) here f.writers f.loop old
    (by rw [dword,code]; rcases status with rfl|rfl <;> rfl) (by rw [octet,zero]; rfl)
  exact ⟨w,h.prepend path⟩

end Dispatch

end JobChannel.Controller
