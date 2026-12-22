import Harness.Proofs.Controller.RecordTables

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

structure RowRefs (s : X86.State σ) (idx pos seen : Nat) (item : Harness.Item) : Prop where
  limit : idx < 8
  record : RecordAt s idx pos seen item
  row : gpr s 15 = field idx 0
  ptr : gpr s 14 = bump replyAddr (atBody pos item)

theorem RowRefs.move (h : RowRefs s idx pos seen item) (q : Delta s t hi) (fixed : Fixed s t) :
    RowRefs t idx pos seen item :=
  ⟨h.limit,rowMove q h.record h.limit,(fixed 15 (by decide)).trans h.row,
    (fixed 14 (by decide)).trans h.ptr⟩

variable [Separate σ] [StackModel σ]

theorem put87c (f : Routines img ed) (args : RowRefs origin idx pos seen item) :
    Piece img ed origin 0x87c 0x890 (Harness.escape (content item)) := by
  intro s d p r delta fixed buf
  have h := args.move delta fixed
  have l := h.record.fits
  have small := sizeLimit (n := (content item).length) (by omega)
  have x : gpr s 15 + 12 = field idx 12 := by rw [h.row]; exact fieldPlus idx 12
  obtain ⟨a,pa,ea⟩ := at87c (p.start f.record)
    (by rw [x]; exact (InData.field h.limit).read p.space)
  rw [x,h.record.window.length,widen32 small] at ea
  obtain ⟨b,pb,eb⟩ := at880 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = bump replyAddr (atBody pos item) := by rw [eb,ea]; exact h.ptr
  have len : dword b 6 = word32 (content item).length := by rw [dword,eb,ea]; exact shrink32 small
  obtain ⟨z,w⟩ := writeEscape (j := 0x888) prev.last f (r.move prev.delta) (invoke883 f.record)
    (unchanged buf pb.mem) arg len small ((bodyInput p.space h.record).move prev.delta)
  obtain ⟨t,pt⟩ := w.test prev.last f.record check888
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put95a (f : Routines img ed) (args : RowRefs origin idx pos seen item) :
    Piece img ed origin 0x95a 0x96a (Harness.escape (content item)) := by
  intro s d p r delta fixed buf
  have h := args.move delta fixed
  have l := h.record.fits
  have small := sizeLimit (n := (content item).length) (by omega)
  have x : gpr s 15 + 12 = field idx 12 := by rw [h.row]; exact fieldPlus idx 12
  obtain ⟨a,pa,ea⟩ := at95a (p.start f.record)
    (by rw [x]; exact (InData.field h.limit).read p.space)
  rw [x,h.record.window.length,widen32 small] at ea
  obtain ⟨b,pb,eb⟩ := at95e pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = bump replyAddr (atBody pos item) := by rw [eb,ea]; exact h.ptr
  have len : dword b 6 = word32 (content item).length := by rw [dword,eb,ea]; exact shrink32 small
  obtain ⟨z,w⟩ := writeEscape (j := 0x966) prev.last f (r.move prev.delta) (invoke961 f.record)
    (unchanged buf pb.mem) arg len small ((bodyInput p.space h.record).move prev.delta)
  obtain ⟨t,pt⟩ := w.test prev.last f.record check966
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

end Writing

end JobChannel.Controller
