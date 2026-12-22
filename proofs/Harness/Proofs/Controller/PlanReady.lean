import Harness.Proofs.Controller.PlanAfter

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

open _root_.JobChannel.Harness (commands readyFor)

def Outcome (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s t : X86.State σ) (turn : Nat) (prior : List Harness.Record)
    (keys : List Bytes) (items : List Harness.Item) : Prop :=
  if (commands items).isEmpty then Exit img s t 0
  else if readyFor cfg prior turn items then
    Admitted img s t turn (cfg.start ++ prior.flatMap Harness.Record.json) items ∧
    Pending t 0 items ∧ Context t origin ed cfg (keys ++ Harness.ids items)
  else Exit img s t 3

theorem Prepared.outcome (p : Prepared img ed cfg origin s t turn
    (cfg.start ++ records.flatMap Harness.Record.json) keys items)
    (last : cfg.last.length = suffixLength) :
    Outcome img ed cfg origin s t turn records keys items := by
  have q := p.gate
  unfold Outcome
  unfold Decision at q
  by_cases empty : (commands items).isEmpty = true
  · rw [ite_eq_left empty] at q ⊢
    exact q
  rw [ite_eq_right empty] at q ⊢
  have gate := agrees (items := items) (turn := turn) cfg records last
  by_cases ok : readyFor cfg records turn items
  · rw [ite_eq_left ok]
    exact p.admitted (Bool.eq_false_iff.mpr empty) (gate.mp ok).1 (gate.mp ok).2
  · rw [ite_eq_right ok]
    rw [ite_eq_right (mt gate.mpr ok)] at q
    exact q

omit [DataModel σ] in
theorem Exit.noTransfer (x : Exit img s t rc) (go : Travel s u) (pc : u.RIP = pcAt 0xb00) :
    False := by
  have eq := x.only go (by rw [Ordinary,pc]; decide)
  rw [eq,x.point.rip] at pc
  exact (by decide : pcAt 0x13 ≠ pcAt 0xb00) pc

end Dispatch

end JobChannel.Controller
