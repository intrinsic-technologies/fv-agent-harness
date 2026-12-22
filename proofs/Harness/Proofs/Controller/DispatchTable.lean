import Harness.Proofs.Controller.DispatchChange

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

theorem Scratch.loadField (m : Scratch s t) (lt : idx < 8) (ok : off+4 ≤ 16 := by decide) :
    memLoad t.external (field idx off) 32 = memLoad s.external (field idx off) 32 := by
  have end_ : row 8 = resultAddr.toNat := by decide
  have upper := rowOrder (i := idx+1) (j := 8) lt
  rw [rowNext] at upper
  refine lowerLoad m.change ?_ (by decide)
  rw [rowNat lt (by omega)]
  change row idx + off + 4 ≤ resultAddr.toNat
  omega

theorem Scratch.row (m : Scratch s t) (h : RecordAt s idx pos seen item) (lt : idx < 8) :
    RecordAt t idx pos seen item := by
  have fit := h.fits
  have off := Parsing.offset (pos := atBody pos item) (by omega)
  have end_ : replyAddr.toNat + replyMax ≤ resultAddr.toNat := by decide
  exact ⟨(m.loadField lt).trans h.code,fun c e => (m.loadField lt).trans (h.name c e),
    ⟨(m.loadField lt).trans h.window.offset,(m.loadField lt).trans h.window.length⟩,
    m.change.resident h.bytes (by omega) (by decide),fit⟩

theorem Scratch.entry (m : Scratch s t) (h : Entry s idx pos seen item) :
    Entry t idx pos seen item :=
  ⟨h.limit,h.valid,m.row h.record h.limit,fun c e => m.id (h.key c e)⟩

theorem Scratch.pending (m : Scratch s t) (h : Pending s idx items) : Pending t idx items := by
  induction items generalizing idx with
  | nil => trivial
  | cons x xs ih =>
    rw [Pending] at h ⊢
    obtain ⟨⟨pos,seen,row⟩,rest⟩ := h
    exact ⟨⟨pos,seen,m.entry row⟩,ih rest⟩

end Dispatch

end JobChannel.Controller
