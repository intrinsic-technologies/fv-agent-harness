import Harness.Proofs.Controller.PlanCount
import Harness.Proofs.Controller.PlanLoopSites
import Harness.Proofs.Controller.PlanStopSites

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

structure Sizing (s : X86.State σ) (n turn before idx : Nat) : Prop extends Batch s n turn where
  saved : memLoad s.external savedEnd 32 = word32 before
  small : before < 2^32
  limit : gpr s 13 = 3
  counter : gpr s 15 = word idx
  next : gpr s 7 = Parsing.field (idx+1) 0

def sizePC (d : Bytes) (items : List Harness.Item) :=
  if d.length + Harness.reserve items ≤ maxRequest then 0x28c else 0x1b9

structure Sized (img : ByteArray) (s t : X86.State σ) (n turn before : Nat)
    (d : Bytes) (items : List Harness.Item) : Prop where
  flow : Along img s t (sizePC d items) driveSP
  batch : Batch t n turn
  ok : d.length + Harness.reserve items ≤ maxRequest → gpr t 15 = word before ∧
    ∃ extra, List.length extra = Harness.reserve items ∧ Buffer t (d ++ extra)
  bad : ¬ d.length + Harness.reserve items ≤ maxRequest → gpr t 13 = 3

theorem Sized.prepend (q : Sized img t u n turn before d items) (prev : Along img s t i driveSP) :
    Sized img s u n turn before d items :=
  ⟨prev.join q.flow,q.batch,q.ok,q.bad⟩

theorem Sized.cons (q : Sized img t u n turn before (d ++ raw) items)
    (prev : Along img s t i driveSP) (sz : raw.length = item.reserve) :
    Sized img s u n turn before d (item :: items) := by
  have len : (d ++ raw).length + Harness.reserve items =
      d.length + Harness.reserve (item :: items) := by
    rw [List.length_append,sz,reserveCons,Nat.add_assoc]
  have pc := q.flow
  rw [sizePC,len] at pc
  refine ⟨prev.join pc,q.batch,?_,?_⟩
  · intro fit
    obtain ⟨k,tail,size,post⟩ := q.ok (by rw [len]; exact fit)
    exact ⟨k,raw ++ tail,by rw [List.length_append,sz,size,reserveCons],
      by rw [← List.append_assoc]; exact post⟩
  · intro fail
    exact q.bad (by rw [len]; exact fail)

theorem tooLarge (q : Along img s t 0x1b9 driveSP) (b : Batch t n turn)
    (limit : gpr t 13 = 3) (fail : ¬d.length + item.reserve ≤ maxRequest) :
    Sized img s t n turn before d (item :: items) := by
  have bad : ¬ d.length + Harness.reserve (item :: items) ≤ maxRequest := by
    rw [reserveCons]; omega
  exact ⟨by rw [sizePC,ite_eq_right bad]; exact q,b,fun ok => (bad ok).elim,fun _ => limit⟩

end Dispatch

end JobChannel.Controller
