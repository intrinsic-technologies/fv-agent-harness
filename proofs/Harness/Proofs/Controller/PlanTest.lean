import Harness.Proofs.Controller.PlanState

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

def checkPC (i n : Nat) := if i < n then 0x232 else 0x27d

structure Compared (s : X86.State σ) (n turn before idx : Nat) : Prop extends Batch s n turn where
  saved : memLoad s.external savedEnd 32 = word32 before
  small : before < 2^32
  limit : gpr s 13 = 3
  counter : gpr s 15 = word idx
  next : gpr s 7 = Parsing.field idx 0
  flag : octet s 0 = if idx < n then 1 else 0

theorem compareCount (p : At img s 0x220 driveSP) (f : Routines img ed)
    (h : Sizing s n turn before idx) (lt : idx < n) :
    ∃ t, Compiled.Cursor dispatchCode s t (checkPC (idx+1) n) ∧ gpr t 4 = gpr s 4 ∧
      Compared t n turn before (idx+1) := by
  obtain ⟨a,pa,ea⟩ := at220 (p.start f.drive)
  rw [h.counter,successor] at ea
  have first := p.read pa (by rw [ea]; rfl)
  obtain ⟨b,pb,eb⟩ := at223 pa (first.last.space.read _ _)
  rw [pa.mem,h.toBatch.value] at eb
  obtain ⟨c,pc,ec,fc⟩ := at22a pb
  have bound := h.size
  have im : gpr b 15 = word (idx+1) := by rw [eb,ea]; rfl
  have nm : gpr b 0 = word n := by rw [eb]; rfl
  rw [im,nm,natWord (by omega),natWord (by omega)] at fc
  obtain ⟨v,pv,ev,fv⟩ := at22d pc
  obtain ⟨t,pt,et⟩ := at230 pv
  rw [fv,cmpAbove,fc] at pt
  rw [fc] at ev
  have cmp : Compiled.Cursor dispatchCode s t (checkPC (idx+1) n) := by
    unfold checkPC
    by_cases more : idx+1 < n
    · rw [ite_eq_left more]; rw [decide_eq_true more] at pt; exact pt
    · rw [ite_eq_right more]; rw [decide_eq_false more] at pt; exact pt
  have path := p.read cmp (by rw [et,ev,ec,eb,ea]; rfl)
  have batch := h.toBatch.move path.delta (by rw [et,ev,ec,eb,ea]; rfl)
    (by rw [et,ev,ec,eb,ea]; rfl)
  refine ⟨t,cmp,by rw [et,ev,ec,eb,ea]; rfl,batch,
    by rw [pt.mem,h.saved],h.small,?_,?_,?_,?_⟩
  · rw [et,ev,ec,eb,ea]; exact h.limit
  · rw [et,ev,ec]; exact im
  · rw [et,ev,ec,eb,ea]; exact h.next
  · rw [octet,et,ev]
    change (mergeGPR 8 (if decide (idx+1 < n) then 1 else 0) (gpr c 0)).setWidth 8 = _
    rw [narrow]; simp

end Dispatch

end JobChannel.Controller
