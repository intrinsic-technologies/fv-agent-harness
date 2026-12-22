import Harness.Proofs.Controller.RecordRender
import Harness.Proofs.Controller.RecordPair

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

variable [StackModel σ] [Separate σ]

theorem finishMessage (p : At img s 0x863 recordSP) (f : Routines img ed)
    (r : Constants s ed) (buf : Buffer s d)
    (row : RowRefs s idx pos seen (.message body))
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) :
    ∃ t, Done img origin s t j d (Harness.Record.message body).json := by
  obtain ⟨a,w⟩ := Piece.run (assistantBody f row) p r buf
  rw [← assistantJson]
  exact w.finish f r old low (end890 f low)

theorem writePair (p : At img s 0x8f1 recordSP) (f : Routines img ed) (r : Constants s ed)
    (buf : Buffer s d) (row : RowRefs s idx pos seen (.call call)) (id : IdRefs s seen call.id)
    (args : ResultArgs s mode out) :
    ∃ t gap, Gap mode out gap ∧ Checked img s t recordSP 0x9c9 0x9da d (paired call ++ gap) := by
  obtain ⟨a,ha⟩ := Piece.run (pairedBody f row id) p r buf
  by_cases fit : d.length + (paired call).length ≤ maxRequest
  · obtain ⟨t,gap,sz,q⟩ := outputBytes (ha.good fit) f (r.move ha.flow.delta)
      (args.keep ha.flow.delta ha.fixed) (ha.buf fit)
    exact ⟨t,gap,sz,ha.then fit q⟩
  · obtain ⟨gap,sz⟩ := Gap.exists mode out
    exact ⟨a,gap,sz,ha.stop fit⟩

theorem finishPair (p : At img s 0x8d2 recordSP) (f : Routines img ed) (r : Constants s ed)
    (buf : Buffer s d) (row : RowRefs s idx pos seen (.call call)) (key : Parsing.KeyAt s seen call.id)
    (index : gpr s 12 = word seen) (args : ResultArgs s mode out)
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) :
    ∃ t gap, Gap mode out gap ∧ Done img origin s t j d (paired call ++ gap ++ Label.closeCall.bytes) := by
  obtain ⟨a,pa,id,row',sp,bp,flag⟩ := findId p f index key row
  have first := p.read pa sp
  obtain ⟨b,gap,sz,q⟩ := writePair first.last f (r.move first.delta) (unchanged buf pa.mem)
    row' id (args.move first.delta bp flag)
  obtain ⟨t,pt⟩ := q.finish f (r.move first.delta)
    (old.move first.delta.change (by decide)) low (end9c9 f low)
  exact ⟨t,gap,sz,pt.before first.route (first.delta.widen (by decide))⟩

end Writing

end JobChannel.Controller
