import Harness.Proofs.Controller.RecordJson
import Harness.Proofs.Controller.RecordLookup
import Harness.Proofs.Controller.RecordTool
import Harness.Proofs.Controller.RecordLabels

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

variable [Separate σ] [StackModel σ]

theorem assistantBody (f : Routines img ed) (row : RowRefs origin idx pos seen (.message body)) :
    Piece img ed origin 0x863 0x890 (assistant body) :=
  Piece.then (put863 f) (put87c f row)

theorem pairedBody (f : Routines img ed) (row : RowRefs origin idx pos seen (.call call))
    (id : IdRefs origin seen call.id) :
    Piece img ed origin 0x8f1 0x9a3 (paired call) :=
  Piece.then (Piece.then (Piece.then (Piece.then (Piece.then (Piece.then
    (Piece.then (put8f1 f id) (put904 f)) (put91d f row)) (put941 f))
      (put95a f row)) (put96a f)) (put97f f id)) (put98e f)

end Writing

end JobChannel.Controller
