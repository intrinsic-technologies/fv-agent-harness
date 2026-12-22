import Harness.Proofs.ServiceDecodePartsStep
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

def loop (tab : Table) (mode : Bool) (expected : Bytes) (obj : Nat) :
    Nat → Nat → List Item → Option (List Item)
  | 0, _, _ => none
  | fuel+1, i, items =>
    match part tab mode expected i items with
    | none => none
    | some out =>
      if (tab.row i).next < (tab.row obj).next then
        loop tab mode expected obj fuel (tab.row i).next out
      else some out

variable [Separate σ] [StackModel σ]

theorem loop_run (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (valid : 0 < obj) (lower : obj < i) (lt : i < (tab.row obj).next)
    (range : obj < tab.limit) (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr)
    (fuel : Nat) (enough : (tab.row obj).next ≤ i + fuel) :
    ∃ u, Result s u ancestor (loop tab mode expected obj fuel i items) := by
  have := h.top obj valid range
  induction fuel generalizing t i items with
  | zero => omega
  | succ fuel ih =>
    have row := h.link i (by omega) (by omega)
    have := row.step
    have step := part_run p h (by omega) (by omega) name ptr
    rw [loop]
    cases eq : part tab mode expected i items with
    | none => rw [eq] at step; exact step
    | some out =>
      rw [eq] at step
      obtain ⟨v,pv⟩ := step
      have adv := advance pv h valid lower lt range
      dsimp only
      split at adv
      · next more =>
        rw [ite_eq_left more]
        obtain ⟨w,pw⟩ := adv
        exact ih pw (by omega) more (by omega)
      · next stop => rw [ite_eq_right stop]; exact adv

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
