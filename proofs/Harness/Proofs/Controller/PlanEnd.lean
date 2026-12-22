import Harness.Proofs.Controller.PlanTest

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

theorem allRows (p : At img s 0x27d driveSP) (f : Routines img ed)
    (h : Compared s n turn before n) (b : Buffer s d) :
    ∃ t, Sized img s t n turn before d [] := by
  obtain ⟨a,pa,ea⟩ := at27d (p.start f.drive)
  have first := p.read pa (by rw [ea]; rfl)
  have loc : gpr a 5 + (-52#64) = savedEnd := by
    have bp : gpr a 5 = mainBP := by rw [ea]; exact h.bp
    rw [bp,endLoc]
  obtain ⟨u,pu,eu⟩ := at280 pa (by rw [loc]; exact first.last.space.stack.read _ _)
  rw [loc,pa.mem,h.saved,widen32 h.small] at eu
  obtain ⟨v,pv,ev,fv⟩ := at284 pu
  obtain ⟨t,pt,et⟩ := at286 pv
  have zero : octet u 0 = 0 := by
    have eq : octet u 0 = octet s 0 := by rw [octet,eu,ea]; rfl
    rw [eq,h.flag,ite_eq_right (Nat.lt_irrefl _)]
  rw [fv,zero] at pt
  have ok : d.length + Harness.reserve [] ≤ maxRequest := b.size
  have prev := p.read pt (by rw [et,ev,eu,ea]; rfl)
  have batch := h.toBatch.move prev.delta (by rw [et,ev,eu,ea]; rfl) (by rw [et,ev,eu,ea]; rfl)
  refine ⟨t,⟨by rw [sizePC,ite_eq_left ok]; exact prev,batch,?_,fun bad => (bad ok).elim⟩⟩
  exact fun _ => ⟨by rw [et,ev,eu]; rfl,[],rfl,by rw [List.append_nil]; exact unchanged b pt.mem⟩

omit [Bindings] in
theorem keepLow (x : Word) : ((x.setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]

theorem lateLimit (p : At img s 0x251 driveSP) (f : Routines img ed)
    (h : Batch s n turn) (limit : gpr s 13 = 3) (flag : octet s 14 = 1) :
    ∃ t, Along img s t 0x1b9 driveSP ∧ Batch t n turn ∧ gpr t 13 = 3 := by
  obtain ⟨a,pa,ea⟩ := at251 (p.start f.drive)
    (by rw [h.bp,endLoc]; exact p.space.stack.read _ _)
  obtain ⟨b,pb,eb⟩ := at255 pa
  obtain ⟨c,pc,ec,fc⟩ := at258 pb
  obtain ⟨t,pt,et⟩ := at25a pc
  have value : octet b 0 = 1 := by
    rw [octet,eb,dword,ea]
    change (((gpr s 14).setWidth 32).setWidth 64).setWidth 8 = _
    rw [keepLow]
    exact flag
  rw [fc,value] at pt
  have prev := p.read pt (by rw [et,ec,eb,ea]; rfl)
  exact ⟨t,prev,h.move prev.delta (by rw [et,ec,eb,ea]; rfl) (by rw [et,ec,eb,ea]; rfl),
    by rw [et,ec,eb,ea]; exact limit⟩

end Dispatch

end JobChannel.Controller
