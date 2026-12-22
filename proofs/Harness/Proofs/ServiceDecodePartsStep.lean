import Harness.Proofs.ServiceDecodePartsNext
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

def projectText (tab : Table) (mode : Bool) (f : Fields.Index) (items : List Item) :
    Option (List Item) :=
  if mode then
    if emptyOptional tab (f.get 18) then
      if emptyOptional tab (f.get 19) then
        let ys := (tab.row (f.get 17)).string.getD []
        if fits items ys then some (items ++ [.message ys]) else none
      else none
    else none
  else some items

def part (tab : Table) (mode : Bool) (expected : Bytes) (i : Nat) (items : List Item) :
    Option (List Item) := do
  let f ← tab.fields i
  if allowed mode f then
    if (tab.row (f.get 9)).string = some expected then
      if textValid mode (tab.row (f.get 17)).string then projectText tab mode f items
      else none
    else none
  else none

def Reached (s ancestor : X86.State σ) (obj i : Nat) (mode : Bool) : Option (List Item) → Prop
  | none => Reject s ancestor
  | some items => ∃ u, Active s u ancestor 0x4886 obj i mode items

variable [Separate σ] [StackModel σ]

theorem projectText_run (p : Checked s t ancestor 0x4831 obj i mode items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit)
    (ok : textValid mode (tab.row (f.get 17)).string = true) :
    Reached s ancestor obj i mode (projectText tab mode f items) := by
  obtain ⟨a,pa⟩ := chooseMode p
  cases mode
  · exact ⟨a,pa.toActive⟩
  · rw [projectText,ite_eq_left (show true = true from rfl)]
    have b := annotations pa h bounds
    split at b
    · next yes =>
      rw [ite_eq_left yes]
      obtain ⟨b,pb⟩ := b
      have c := logprobs pb h bounds
      split at c
      · next valid =>
        rw [ite_eq_left valid]
        obtain ⟨c,pc⟩ := c
        cases eq : (tab.row (f.get 17)).string with
        | none => rw [eq] at ok; contradiction
        | some ys =>
          have run := stageText pc h bounds eq
          change Reached _ _ _ _ _ (if fits items ys then some (items ++ [.message ys]) else none)
          split at run
          · next fit => rw [ite_eq_left fit]; exact run
          · next full => rw [ite_eq_right full]; exact run
      · next bad => rw [ite_eq_right bad]; exact c
    · next bad => rw [ite_eq_right bad]; exact b

theorem part_run (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (pos : 0 < i) (lt : i < tab.limit)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr) :
    Reached s ancestor obj i mode (part tab mode expected i items) := by
  have run := checkFields p h pos lt
  unfold part
  cases eq : tab.fields i with
  | none => rw [eq] at run; exact run
  | some f =>
    rw [eq] at run
    dsimp only [Option.bind_eq_bind,Option.bind] at *
    have bounds := h.below pos lt eq
    split at run
    · next ok =>
      rw [ite_eq_left ok]
      obtain ⟨a,pa⟩ := run
      have typed := checkType pa h bounds name ptr
      split at typed
      · next yes =>
        rw [ite_eq_left yes]
        obtain ⟨b,pb⟩ := typed
        have text := checkText pb h bounds
        split at text
        · next valid =>
          rw [ite_eq_left valid]
          obtain ⟨c,pc⟩ := text
          exact projectText_run pc h bounds valid
        · next bad => rw [ite_eq_right bad]; exact text
      · next bad => rw [ite_eq_right bad]; exact typed
    · next bad => rw [ite_eq_right bad]; exact run

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
