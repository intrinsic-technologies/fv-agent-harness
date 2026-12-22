import Harness.Proofs.Controller.PlanReserve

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

def backPC (d : Bytes) (item : Harness.Item) :=
  if d.length + item.reserve ≤ maxRequest then 0x220 else 0x251

theorem checkReserve (p : At img s 0x249 driveSP) (f : Routines img ed)
    (h : Queued s n turn before idx) (value : gpr s 0 = success d.length item.reserve) :
    ∃ t, Compiled.Cursor dispatchCode s t (backPC d item) ∧ gpr t 4 = gpr s 4 ∧
      Sizing t n turn before idx ∧ octet t 14 = 1 := by
  obtain ⟨a,pa,ea⟩ := at249 (p.start f.drive)
    (by rw [h.bp,nextLoc]; exact p.space.stack.read _ _)
  rw [h.bp,nextLoc,h.next] at ea
  obtain ⟨b,pb,eb,fb⟩ := at24d pa
  obtain ⟨t,pt,et⟩ := at24f pb
  have res : dword a 0 = (success d.length item.reserve).setWidth 32 := by
    rw [dword,ea,← value]; rfl
  rw [fb,res,success] at pt
  have path : Compiled.Cursor dispatchCode s t (backPC d item) := by
    unfold backPC
    by_cases fit : d.length + item.reserve ≤ maxRequest
    · rw [ite_eq_left fit] at pt ⊢; exact pt
    · rw [ite_eq_right fit] at pt ⊢; exact pt
  have fixed := (((Fixed.refl s).write ea).same eb).same et
  have cur := h.move (.still path.mem) fixed
  exact ⟨t,path,by rw [et,eb,ea]; rfl,⟨cur.toBatch,cur.saved,cur.small,cur.limit,cur.counter,
    by rw [et,eb,ea]; rfl⟩,cur.flag⟩

end Dispatch

end JobChannel.Controller
