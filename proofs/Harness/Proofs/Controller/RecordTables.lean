import Harness.Proofs.Controller.RecordRange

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

open Parsing

theorem keyMove (q : Delta s t hi) (k0 : KeyAt s k d) : KeyAt t k d := by
  have len : d.length ≤ 64 := k0.fits.2
  have idx := InData.id (off := 0) (n := 1) k0.limit
  have data := InData.id (off := 1) (n := d.length) k0.limit (by omega)
  exact ⟨k0.limit,k0.fits,(q.load idx.low idx.below).trans k0.length,
    q.bytes k0.bytes data.low data.below⟩

theorem keysMove (q : Delta s t hi) (h : Known s keys) : Known t keys :=
  ⟨h.fit,q.idCount.trans h.count,fun i lt => keyMove q (h.table i lt)⟩

theorem rowMove (q : Delta s t hi) (h : RecordAt s idx pos seen item) (lt : idx < 8) :
    RecordAt t idx pos seen item := by
  have data := InData.reply h.fits
  exact ⟨(fieldLoad q lt).trans h.code,fun c e => (fieldLoad q lt).trans (h.name c e),
    ⟨(fieldLoad q lt).trans h.window.offset,(fieldLoad q lt).trans h.window.length⟩,
    q.bytes h.bytes data.low data.below,h.fits⟩

theorem bodyInput (m : Storage s) (h : RecordAt s idx pos seen item) :
    Stable s (bump replyAddr (atBody pos item)) (content item) :=
  (InData.reply h.fits).stable m h.bytes

theorem idInput (m : Storage s) (h : KeyAt s k d) : Stable s (idByte k 1) d := by
  have len : d.length ≤ 64 := h.fits.2
  exact (InData.id h.limit (by omega)).stable m h.bytes

end Writing

end JobChannel.Controller
