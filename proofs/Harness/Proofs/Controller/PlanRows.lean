import Harness.Proofs.Controller.RecordWrite
import Harness.Proofs.Controller.ParseExact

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
open _root_.JobChannel.Harness (Item ids)

def Pending (s : X86.State σ) : Nat → List Item → Prop
  | _, [] => True
  | idx, item :: rest =>
    (∃ pos seen, Entry s idx pos seen item) ∧ Pending s (idx+1) rest

theorem moveRows (h : Pending s idx items) (m : Delta s t hi) : Pending t idx items := by
  induction items generalizing idx with
  | nil => trivial
  | cons item rest ih =>
    rw [Pending] at h ⊢
    obtain ⟨⟨pos,seen,row⟩,tail⟩ := h
    exact ⟨⟨pos,seen,row.move m⟩,ih tail⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem nextKey (h : Known s (keys ++ raw :: k1)) : KeyAt s keys.length raw := by
  have lt : keys.length < (keys ++ raw :: k1).length := by
    rw [List.length_append,List.length_cons]; omega
  have k := h.table keys.length lt
  rw [List.getElem_append_right (Nat.le_refl _)] at k
  simp only [Nat.sub_self,List.getElem_cons_zero] at k
  exact k

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem pending (h : Records s idx pos keys.length items) (ok : items.all Item.valid = true)
    (fit : idx + items.length ≤ 8) (table : Known s (keys ++ ids items)) :
    Pending s idx items := by
  induction items generalizing idx pos keys with
  | nil => trivial
  | cons item rest ih =>
    rw [List.length_cons] at fit
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [Records] at h
    rw [Pending]
    refine ⟨⟨pos,keys.length,by omega,ok.1,h.1,?_⟩,?_⟩
    · intro c eq
      subst item
      have id : ids (.call c :: rest) = c.id :: ids rest := by
        simp [ids,Harness.commands,Item.asCall]
      rw [id] at table
      exact nextKey table
    · let more := keys ++ ids [item]
      have join : keys ++ ids (item :: rest) = more ++ ids rest := by
        unfold more
        rw [List.append_assoc]
        unfold ids Harness.commands
        rw [← List.map_append,← List.filterMap_append]; rfl
      rw [join] at table
      apply ih (pos := pos+item.encode.length) _ ok.2 (by omega) table
      rw [show more.length = keys.length + (ids [item]).length from List.length_append]
      exact h.2

end Dispatch

end JobChannel.Controller
