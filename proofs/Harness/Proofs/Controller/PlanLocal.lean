import Harness.Proofs.Controller.RecordWrite
import Harness.Proofs.Controller.DispatchStores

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

def mainBP : Word := driveSP+64
def savedEnd : Word := driveSP+12
def savedNext : Word := driveSP+16

section
omit [Bindings]

theorem endLoc : mainBP + (-52#64) = savedEnd := by decide
theorem nextLoc : mainBP + (-48#64) = savedNext := by decide

theorem mainBase (x : Word) (h : x + (-64#64) = driveSP) : x = mainBP := by
  show x = driveSP+64
  rw [← h,BitVec.add_assoc]
  exact (plus_zero x).symm

theorem afterRow (idx : Nat) : Parsing.field idx 0 + 16 = Parsing.field (idx+1) 0 := by
  rw [Parsing.field,Parsing.field,Parsing.rowNext,Nat.add_zero,Nat.add_zero]
  exact (BitVec.ofNat_add ..).symm

omit [PhysicalMemory σ] translation events in
theorem cmpNotEqual (x : X86.State σ) : cond x 4 = !(cond x 5) := by
  rw [CoreTransfer.cond,CoreTransfer.cond,condHolds_4,condHolds_5,Bool.not_not]

omit [PhysicalMemory σ] translation events in
theorem cmpAbove (x : X86.State σ) : cond x 3 = !(cond x 2) := by
  rw [CoreTransfer.cond,CoreTransfer.cond,condHolds_3,condHolds_2]

end

theorem upperLoad (m : Binary.Change s t lo hi) (start : hi ≤ x.toNat := by decide)
    (small : x.toNat + n/8 ≤ 2^64 := by decide) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [m.other]
  right
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem lowerLoad (m : Binary.Change s t lo hi) (end_ : x.toNat+n/8 ≤ lo := by decide)
    (small : lo ≤ 2^64 := by decide) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [m.other]
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

end Dispatch

end JobChannel.Controller
