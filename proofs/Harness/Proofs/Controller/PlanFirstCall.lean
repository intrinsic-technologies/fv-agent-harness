import Harness.Proofs.Controller.PlanFirst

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

def firstPC (d : Bytes) (item : Harness.Item) :=
  if d.length + item.reserve ≤ maxRequest then 0x207 else 0x26f

theorem checkFirst (p : At img s 0x1fd driveSP) (f : Routines img ed)
    (h : First s n turn before) (value : gpr s 0 = success d.length item.reserve) :
    ∃ t, Compiled.Cursor dispatchCode s t (firstPC d item) ∧ gpr t 4 = gpr s 4 ∧
      First t n turn before ∧ gpr t 13 = 3 := by
  obtain ⟨a,pa,ea⟩ := at1fd (p.start f.drive)
  obtain ⟨b,pb,eb,fb⟩ := at203 pa
  obtain ⟨t,pt,et⟩ := at205 pb
  have v : dword a 0 = (success d.length item.reserve).setWidth 32 := by
    rw [dword,ea,← value]; rfl
  rw [fb,v,success] at pt
  have pc : Compiled.Cursor dispatchCode s t (firstPC d item) := by
    unfold firstPC
    by_cases fit : d.length + item.reserve ≤ maxRequest
    · rw [ite_eq_left fit] at pt ⊢; exact pt
    · rw [ite_eq_right fit] at pt ⊢; exact pt
  have batch := h.toBatch.move (Delta.still (hi := 0) pt.mem)
    (by rw [et,eb,ea]; rfl) (by rw [et,eb,ea]; rfl)
  exact ⟨t,pc,by rw [et,eb,ea]; rfl,⟨batch,by rw [et,eb,ea]; exact h.saved,
    by rw [pt.mem,h.flag]⟩,by rw [et,eb,ea]; rfl⟩

variable [StackModel σ] [Separate σ]

theorem sizeFirst (p : At img s 0x1ee driveSP) (f : Routines img ed) (r : Constants s ed)
    (q : First s n turn d.length) (ptr : gpr s 14 = Parsing.field 0 0)
    (h : Entry s 0 pos seen item) (buf : Buffer s d) :
    ∃ t raw, Along img s t (firstPC d item) driveSP ∧ First t n turn d.length ∧
      gpr t 13 = 3 ∧ List.length raw = item.reserve ∧
      (d.length + item.reserve ≤ maxRequest → Buffer t (d ++ raw)) := by
  obtain ⟨a,pa,ea⟩ := at1ee (p.start f.drive)
  obtain ⟨b,pb,eb⟩ := at1f1 pa
  obtain ⟨c,pc,ec⟩ := at1f6 pb
  rw [BitVec.xor_self] at ec
  have prev := p.read pc (by rw [ec,eb,ea]; rfl)
  have arg : gpr c 7 = Parsing.field 0 0 := by rw [ec,eb,ea]; exact ptr
  obtain ⟨u,raw,sz,w⟩ := writeRecord (j := 0x1fd) prev.last f (r.move prev.delta)
    (invoke1f8 f.drive) (unchanged buf pc.mem) (h.move prev.delta) arg
    (by rw [dword,ec,eb]; rfl) (empty c) (by rw [dword,ec]; rfl)
  have len : raw.length = item.reserve := sz
  have delta := w.delta
  rw [prev.last.depth] at delta
  have keep := ((((Fixed.refl s).write ea).write eb).write ec).then w.regs
  have first := q.move ((Delta.still pc.mem).then delta) keep
  have value := w.value
  rw [len] at value
  have path := prev.join (prev.last.back w.toBack)
  obtain ⟨t,pt,sp,post,limit⟩ := checkFirst (d := d) (item := item) path.last f first value
  exact ⟨t,raw,path.extend pt sp,post,limit,len,fun ok =>
    unchanged (w.ok (by rw [len]; exact ok)) pt.mem⟩

end Dispatch

end JobChannel.Controller
