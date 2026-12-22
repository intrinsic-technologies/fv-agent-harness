import Harness.Proofs.Controller.PlanStop
import Harness.Proofs.Controller.PlanReset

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
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing

def fitsBatch (d : Bytes) (items : List Harness.Item) : Prop :=
  d.length + Harness.reserve items + suffixLength ≤ maxRequest

instance (d : Bytes) (items : List Harness.Item) : Decidable (fitsBatch d items) :=
  by unfold fitsBatch; infer_instance

structure Admitted (img : ByteArray) (s t : X86.State σ) (turn : Nat)
    (d : Bytes) (items : List Harness.Item) : Prop where
  flow : Along img s t 0x2c0 driveSP
  batch : Batch t items.length turn
  zero : gpr t 14 = 0
  restored : Buffer t d

theorem Admitted.prepend (h : Admitted img t u turn d items) (p : Along img s t i driveSP) :
    Admitted img s u turn d items := ⟨p.join h.flow,h.batch,h.zero,h.restored⟩

variable [Separate σ] [StackModel σ]

theorem suffixDecision (p : At img s 0x28c driveSP) (f : Driver img ed) (old : Saved s origin)
    (h : Batch s items.length turn) (buf : Buffer s (d ++ extra)) (size : gpr s 15 = word d.length)
    (len : extra.length = Harness.reserve items) :
    ∃ t, if fitsBatch d items then Admitted img s t turn d items else Exit img s t 3 := by
  obtain ⟨a,pa,keep,sp⟩ := testSuffix p f.writers buf
  have prev := p.read pa sp
  have next := prev.last
  rw [suffixPC,List.length_append,len] at next
  by_cases fit : fitsBatch d items
  · rw [ite_eq_left (show d.length + Harness.reserve items + suffixLength ≤ maxRequest from fit)] at next
    obtain ⟨t,pt,b,z,restored⟩ := reset next f.writers (h.keep prev.delta keep)
      (unchanged buf pa.mem) ((keep 15 (by decide)).trans size)
    exact ⟨t,by rw [ite_eq_left fit]; exact ⟨prev.join pt,b,z,restored⟩⟩
  · rw [ite_eq_right (show ¬d.length + Harness.reserve items + suffixLength ≤ maxRequest from fit)] at next
    obtain ⟨t,x⟩ := limitExit next f (old.move prev.delta)
    exact ⟨t,by rw [ite_eq_right fit]; exact x.prepend prev.route⟩

theorem capacity (p : At img s 0x1df driveSP) (f : Driver img ed) (r : Constants s ed)
    (old : Saved s origin) (h : Batch s items.length turn) (rows : Pending s 0 items)
    (ptr : gpr s 14 = itemsAddr) (len : gpr s 15 = word d.length) (buf : Buffer s d) :
    ∃ t, if fitsBatch d items then Admitted img s t turn d items else Exit img s t 3 := by
  obtain ⟨a,q⟩ := sizeAll p f.writers r h rows ptr len buf
  have next := q.flow.last
  have stack := old.move q.flow.delta
  by_cases ok : d.length + Harness.reserve items ≤ maxRequest
  · rw [sizePC,ite_eq_left ok] at next
    obtain ⟨size,extra,sz,post⟩ := q.ok ok
    obtain ⟨t,w⟩ := suffixDecision next f stack q.batch post size sz
    refine ⟨t,?_⟩
    by_cases fit : fitsBatch d items
    · rw [ite_eq_left fit] at w ⊢; exact w.prepend q.flow
    · rw [ite_eq_right fit] at w ⊢; exact w.prepend q.flow.route
  · rw [sizePC,ite_eq_right ok] at next
    have fail : ¬ fitsBatch d items := by unfold fitsBatch; omega
    obtain ⟨t,x⟩ := stopInput (rc := 3) next f stack (by rw [dword,q.bad ok]; rfl)
    exact ⟨t,by rw [ite_eq_right fail]; exact x.prepend q.flow.route⟩

end Dispatch

end JobChannel.Controller
