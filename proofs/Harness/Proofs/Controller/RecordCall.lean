import Harness.Proofs.Controller.RecordSpill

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

theorem selectedCall (p : At img s 0x8b9 recordSP) (f : Routines img ed)
    (r : Constants s ed) (buf : Buffer s d) (h : Selected s idx pos seen call mode out)
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) :
    ∃ t gap, Gap mode out gap ∧ Done img origin s t j d (rendered call gap) := by
  obtain ⟨a,w⟩ := Piece.run (put8b9 f) p r buf
  have keep := old.move w.flow.delta.change (by decide)
  have delta := w.flow.delta.widen (hi := driveSP.toNat) (by decide)
  by_cases fit : d.length + Label.callId.bytes.length ≤ maxRequest
  · obtain ⟨t,gap,sz,q⟩ := finishPair (w.good fit) f (r.move w.flow.delta) (w.buf fit)
      (h.row.move w.flow.delta w.fixed) (keyMove w.flow.delta h.key)
      ((w.fixed 12 (by decide)).trans h.index) (h.args.keep w.flow.delta w.fixed) keep low
    refine ⟨t,gap,sz,?_⟩
    simpa only [rendered,List.append_assoc] using q.add (d := d) (raw := Label.callId.bytes)
      w.flow.route delta
  · obtain ⟨gap,sz⟩ := Gap.exists mode out
    have bad : ¬ d.length + (rendered call gap).length ≤ maxRequest := by
      simp only [rendered,List.length_append]
      omega
    obtain ⟨t,q⟩ := failed (w.bad fit) f keep low bad
    exact ⟨t,gap,sz,q.before w.flow.route delta⟩

theorem finishCall (p : At img s 0x8af recordSP) (f : Routines img ed)
    (r : Constants s ed) (buf : Buffer s d) (row : RowRefs s idx pos seen (.call call))
    (key : Parsing.KeyAt s seen call.id) (bp : gpr s 5 = recordBP)
    (flag : dword s 6 = reserveFlag mode) (output : Output s mode out)
    (len : dword s 2 = word32 out.length)
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) :
    ∃ t gap, Gap mode out gap ∧ Done img origin s t j d (rendered call gap) := by
  obtain ⟨a,pa,walk,delta,h,ba⟩ := saveCount p f row key bp flag output len buf
  obtain ⟨t,gap,sz,q⟩ := selectedCall pa f (r.move delta) ba h
    (old.move delta.change (Nat.le_refl _)) low
  exact ⟨t,gap,sz,q.before walk (delta.widen (by decide))⟩

end Writing

end JobChannel.Controller
