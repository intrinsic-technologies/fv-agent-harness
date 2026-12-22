import Harness.Proofs.Controller.PlanRows
import Harness.Proofs.Controller.PlanLocal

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

structure Batch (s : X86.State σ) (n turn : Nat) : Prop where
  count : memLoad s.external replyAddr 8 = n.toUInt8.toBitVec
  size : 0 < n ∧ n ≤ 8
  bp : gpr s 5 = mainBP
  round : gpr s 3 = word turn

theorem Batch.move (h : Batch s n turn) (m : Delta s t hi)
    (bp : gpr t 5 = gpr s 5) (round : gpr t 3 = gpr s 3) : Batch t n turn :=
  ⟨(m.load (by decide) (by decide)).trans h.count,h.size,bp.trans h.bp,round.trans h.round⟩

theorem Batch.keep (h : Batch s n turn) (m : Delta s t hi) (fixed : Fixed s t) :
    Batch t n turn := h.move m fixed.bp (fixed 3 (by decide))

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Batch.nz (h : Batch s n turn) : (memLoad s.external replyAddr 8 == 0) = false := by
  have := h.size
  rw [h.count]
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have len : n.toUInt8.toBitVec.toNat = n := Parsing.encodeSize (by omega)
  rw [eq] at len
  change 0 = n at len
  omega

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Batch.value (h : Batch s n turn) :
    (memLoad s.external replyAddr 8).setWidth 64 = word n := by
  have := h.size
  rw [h.count,Parsing.widenByte (by omega)]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem countOfReply (h : Resident s.external replyAddr (Harness.serialize items)) :
    memLoad s.external replyAddr 8 = items.length.toUInt8.toBitVec := by
  have first := resident8 h 0 (by simp [Harness.serialize])
  rw [bump_zero] at first
  exact first

omit [Bindings] in
theorem bufferSmall (h : n ≤ maxRequest) : n < 2^32 := Nat.lt_of_le_of_lt h (by decide)

omit [Bindings] in
theorem reserveCons (x : Harness.Item) (xs : List Harness.Item) :
    Harness.reserve (x :: xs) = x.reserve + Harness.reserve xs := by
  simp only [Harness.reserve,List.map_cons,List.sum_cons]

end Dispatch

end JobChannel.Controller
