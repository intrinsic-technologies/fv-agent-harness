import Harness.Proofs.Controller.RecordCall
import Harness.Proofs.Controller.RecordEntry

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

structure Entry (s : X86.State σ) (idx pos seen : Nat) (item : Harness.Item) : Prop where
  limit : idx < 8
  valid : item.valid = true
  record : RecordAt s idx pos seen item
  key : ∀ c, item = .call c → KeyAt s seen c.id

theorem Entry.move (p : Entry s idx pos seen item) (m : Delta s t hi) :
    Entry t idx pos seen item :=
  ⟨p.limit,p.valid,rowMove m p.record p.limit,fun c e => keyMove m (p.key c e)⟩

def selectedPC : Harness.Item → Nat
  | .message _ => 0x863
  | .call _ => 0x8af

omit [Bindings] in
theorem tagPC (item : Harness.Item) :
    (if !((word32 (kind item).toNat) == 7) then 0x8af else 0x863) = selectedPC item := by
  cases item with
  | message _ => rfl
  | call c =>
    have all : ∀ x : Harness.Tool, (word32 x.tag.toNat == 7) = false := by intro x; cases x <;> decide
    rw [kind,all]; rfl

theorem selectRow (p : At img s 0x84e recordSP) (f : Routines img ed)
    (h : Entry s idx pos seen item) (arg : gpr s 7 = field idx 0) :
    ∃ t, Compiled.Cursor (recordCode ed) s t (selectedPC item) ∧ RowRefs t idx pos seen item ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧ gpr t 6 = gpr s 6 ∧ gpr t 2 = gpr s 2 := by
  obtain ⟨a,pa,ea⟩ := at84e (p.start f.record)
  have first := p.read pa (by rw [ea]; rfl)
  have loc : gpr a 7 + 8 = field idx 8 := by
    rw [ea]; change gpr s 7 + 8 = _
    rw [arg]; exact fieldPlus idx 8
  obtain ⟨b,pb,eb⟩ := at851 pa (by rw [loc]; exact (InData.field h.limit).read first.last.space)
  have small : atBody pos item < 2^32 := sizeLimit (by have := h.record.fits; omega)
  rw [loc,pa.mem,h.record.window.offset,widen32 small] at eb
  obtain ⟨c,pc,ec⟩ := at854 pb
  obtain ⟨v,pv,ev⟩ := at85b pc
  have prev := p.read pv (by rw [ev,ec,eb,ea]; rfl)
  have code : gpr v 7 + 0 = field idx 0 := by rw [plus_zero,ev,ec,eb,ea]; exact arg
  obtain ⟨w,pw,ew,fw⟩ := at85e pv (by rw [code]; exact (InData.field h.limit).read prev.last.space)
  obtain ⟨t,pt,et⟩ := at861 pw
  rw [fw,code,pv.mem,h.record.code,tagPC] at pt
  have q : Delta s t (upper recordSP) := .still pt.mem
  refine ⟨t,pt,⟨h.limit,rowMove q h.record h.limit,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [et,ew,ev,ec,eb,ea]; exact arg
  · rw [et,ew,ev,ec,eb]; rfl
  all_goals rw [et,ew,ev,ec,eb,ea]; rfl

end Writing

end JobChannel.Controller
