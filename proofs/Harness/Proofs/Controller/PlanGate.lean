import Harness.Proofs.Controller.PlanTurn
import Harness.Spec.Channel.Harness.Core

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

def Decision (img : ByteArray) (s t : X86.State σ) (turn : Nat)
    (d : Bytes) (items : List Harness.Item) : Prop :=
  if (Harness.commands items).isEmpty then Exit img s t 0
  else if 5 ≤ turn ∧ fitsBatch d items then Admitted img s t turn d items else Exit img s t 3

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem finished (items : List Harness.Item) :
    Parsing.result (Harness.ids items).length = if (Harness.commands items).isEmpty then 0 else 4 := by
  rw [Parsing.result,Harness.ids,List.length_map]
  cases Harness.commands items <;> rfl

omit [Bindings] in
theorem agrees (cfg : Harness.Config) (history : List Harness.Record)
    (suffix : cfg.last.length = suffixLength) :
    Harness.readyFor cfg history turn items ↔
      5 ≤ turn ∧ fitsBatch (cfg.start ++ history.flatMap Harness.Record.json) items := by
  unfold Harness.readyFor fitsBatch Harness.request
  rw [List.length_append,suffix]
  change (5 ≤ turn ∧ _ ≤ maxRequest) ↔ _
  omega

variable [StackModel σ] [Separate σ]

theorem preflight (p : At img s 0x1c6 driveSP) (f : Driver img ed) (r : Constants s ed)
    (old : Saved s origin) (h : Batch s items.length turn) (bound : turn < 2^32)
    (rows : Pending s 0 items) (ptr : gpr s 14 = itemsAddr)
    (len : gpr s 15 = word d.length) (buf : Buffer s d)
    (rc : gpr s 0 = Parsing.result (Harness.ids items).length) :
    ∃ t, Decision img s t turn d items := by
  obtain ⟨a,pa,ea,fa⟩ := at1c6 (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at1c9 pa
  rw [finished] at rc
  rw [fa,dword,rc] at pb
  have prev := p.same pb (eb.trans ea)
  have next := prev.last
  by_cases stop : (Harness.commands items).isEmpty = true
  · rw [ite_eq_left stop] at next rc
    obtain ⟨t,q⟩ := earlyExit (rc := 0) next f (old.move prev.delta)
      (by rw [dword,eb,ea,rc]; rfl)
    exact ⟨t,by rw [Decision,ite_eq_left stop]; exact q.prepend prev.route⟩
  · rw [ite_eq_right stop] at next
    have kept := (Fixed.refl s).same (eb.trans ea)
    obtain ⟨t,q⟩ := checkTurn next f (r.move prev.delta) (old.move prev.delta)
      (h.keep prev.delta kept) bound (moveRows rows prev.delta)
      (by rw [eb,ea,ptr]) (by rw [eb,ea,len]) (unchanged buf pb.mem)
    refine ⟨t,?_⟩
    rw [Decision,ite_eq_right stop]
    split at q <;> rename_i ok
    · rw [ite_eq_left ok]; exact q.prepend prev
    · rw [ite_eq_right ok]; exact q.prepend prev.route

end Dispatch

end JobChannel.Controller
