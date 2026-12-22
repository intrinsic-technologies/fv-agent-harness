import Harness.Proofs.Controller.PlanAfter
import Harness.Proofs.Controller.DispatchSites
import Harness.Proofs.Controller.ParseRegisters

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

open Parsing

structure Index (s : X86.State σ) (n turn idx : Nat) : Prop extends Batch s n turn where
  atRow : gpr s 14 = word idx

theorem Index.move (q : Index s n turn idx) (m : Delta s t hi) (bp : gpr t 5 = gpr s 5)
    (round : gpr t 3 = gpr s 3) (next : gpr t 14 = gpr s 14) : Index t n turn idx :=
  ⟨q.toBatch.move m bp round,next.trans q.atRow⟩

theorem Index.keep (q : Index s n turn idx) (m : Delta s t hi) (k : Fixed s t) :
    Index t n turn idx := q.move m k.bp (k 3 (by decide)) (k 14 (by decide))

def rowPC : Harness.Item → Nat
  | .message _ => 0x2da
  | .call _ => 0x310

structure Chosen (s : X86.State σ) (idx : Nat) (item : Harness.Item) : Prop where
  size : gpr s 12 = word (16*idx)
  base : gpr s 1 = itemsAddr
  tag : gpr s 0 = (word32 (kind item).toNat).setWidth 64
  init : gpr s 15 = 0

omit [Bindings] in
theorem decideRow (item : Harness.Item) :
    (if !(word32 (kind item).toNat == 7) then 0x310 else 0x2da) = rowPC item := by
  cases item with
  | message _ => rfl
  | call c =>
    have test : ∀ x : Harness.Tool, (word32 x.tag.toNat == 7) = false := by intro x; cases x <;> decide
    rw [kind,test]; rfl

theorem chooseRow (p : At img s 0x2c0 driveSP) (f : Routines img ed) (q : Index s n turn idx)
    (h : Entry s idx pos seen item) :
    ∃ t, Compiled.Cursor dispatchCode s t (rowPC item) ∧ gpr t 4 = gpr s 4 ∧
      Index t n turn idx ∧ Chosen t idx item := by
  obtain ⟨a,pa,ea⟩ := at2c0 (p.start f.drive)
  obtain ⟨b,pb,eb⟩ := at2c3 pa
  obtain ⟨c,pc,ec⟩ := at2c7 pb
  have offset : gpr c 12 = word (16*idx) := by rw [ec,eb,ea,q.atRow]; exact shift idx
  have base : gpr c 1 = itemsAddr := by rw [ec]; rfl
  have loc : gpr c 12 + (gpr c 1 <<< 0) + 0 = field idx 0 := by
    rw [offset,base,rowZero]
  have prev := p.read pc (by rw [ec,eb,ea]; rfl)
  obtain ⟨u,pu,eu⟩ := at2ce pc (by rw [loc]; exact (InData.field h.limit).read prev.last.space)
  rw [loc,pc.mem,h.record.code] at eu
  obtain ⟨v,pv,ev⟩ := at2d2 pu
  rw [BitVec.xor_self] at ev
  obtain ⟨w,pw,ew,fw⟩ := at2d5 pv
  obtain ⟨t,pt,et⟩ := at2d8 pw
  have tag : dword v 0 = word32 (kind item).toNat := by rw [dword,ev,eu]; exact low32 _
  rw [fw,tag,decideRow] at pt
  have stable : Index t n turn idx := q.move (Delta.still (hi := 0) pt.mem)
    (by rw [et,ew,ev,eu,ec,eb,ea]; rfl) (by rw [et,ew,ev,eu,ec,eb,ea]; rfl)
    (by rw [et,ew,ev,eu,ec,eb,ea]; rfl)
  refine ⟨t,pt,by rw [et,ew,ev,eu,ec,eb,ea]; rfl,stable,?_,?_,?_,?_⟩
  · rw [et,ew,ev,eu]; exact offset
  · rw [et,ew,ev,eu]; exact base
  · rw [et,ew,ev,eu]; rfl
  · rw [et,ew,ev]; rfl

end Dispatch

end JobChannel.Controller
