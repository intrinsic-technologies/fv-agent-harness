import Harness.Proofs.Controller.RenderNext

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

def loopPC : List Harness.Item → Nat
  | [] => 0x40b
  | _::_ => 0x2c0

structure Progress (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s : X86.State σ) (keys : List Bytes) (n turn idx : Nat) (d : Bytes)
    (items : List Harness.Item) : Prop where
  point : At img s (loopPC items) driveSP
  finished : items = [] → octet s 15 = 1
  context : Context s origin ed cfg keys
  index : Index s n turn idx
  size : idx + items.length = n
  pending : Pending s idx items
  transcript : Buffer s d
  room : fitsBatch d items

theorem Progress.start (post : Admitted img s t turn d items)
    (rows : Pending t 0 items) (c : Context t origin ed cfg keys)
    (fit : fitsBatch d items) :
    Progress img ed cfg origin t keys items.length turn 0 d items := by
  have nonempty : items ≠ [] := List.ne_nil_of_length_pos post.batch.size.1
  refine ⟨?_,fun h => (nonempty h).elim,c,⟨post.batch,post.zero⟩,
    Nat.zero_add _,rows,post.restored,fit⟩
  have here : loopPC items = 0x2c0 := by cases items <;> first | contradiction | rfl
  rw [here]; exact post.flow.last

theorem Progress.first (h : Progress img ed cfg origin s keys n turn idx d (item :: items)) :
    ∃ pos seen, Entry s idx pos seen item := by
  have all := h.pending
  rw [Pending] at all
  exact all.1

theorem Progress.atItem (h : Progress img ed cfg origin s keys n turn idx d (item :: items)) :
    At img s 0x2c0 driveSP := h.point

theorem Progress.lt (h : Progress img ed cfg origin s keys n turn idx d (item :: items)) :
    idx < n := by rw [← h.size,List.length_cons]; omega

omit [Bindings] in
theorem loopAfter (len : idx + (item :: items).length = n) :
    advancePC idx n = loopPC items := by
  cases items <;> simp only [advancePC,loopPC,List.length_cons,List.length_nil] at * <;>
    split <;> first | rfl | omega

omit [Bindings] in
theorem roomNext (fit : fitsBatch d (record.item :: items)) (good : record.good) :
    d.length + record.item.reserve ≤ maxRequest ∧ fitsBatch (d ++ record.json) items := by
  have le := Harness.Record.within good
  unfold fitsBatch at *
  rw [reserveCons] at fit
  rw [List.length_append]
  omega

end Dispatch

end JobChannel.Controller
