import Harness.Proofs.Controller.ParseCall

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

open _root_.JobChannel.Harness

omit [Bindings] in
theorem headIds (x : Item) (xs : List Item) :
    ids (x :: xs) = ids [x] ++ ids xs := by
  cases x <;> simp [ids,commands,Item.asCall,List.filterMap_cons]

omit [Bindings] in
theorem countOne (x : Item) : (ids [x]).length ≤ 1 := by
  cases x with
  | message _ => exact Nat.zero_le 1
  | call _ => exact Nat.le_refl 1

omit [Bindings] in
theorem hasTag (x : Item) : 0 < x.encode.length := by
  cases x <;> simp [Item.encode,Frame.bytes,Frame.header]

variable [StackModel σ] [Separate σ]

theorem one (p : Active img s 0x520) (f : parseCode.found img) (text : utfCode.found img)
    (l : Loop s size cnt idx pos calls keys.length) (r : InBounds size cnt idx pos calls keys.length)
    (table : Known s keys) (src : Suffix s pos size (item.encode ++ rest))
    (ok : item.valid = true) (fresh : (keys ++ ids [item]).Nodup)
    (limit : (keys ++ ids [item]).length ≤ 4096) :
    ∃ t, Flow img s t 0x556 (arrays idx keys.length) ∧
      Loop t size cnt idx (pos+item.encode.length) (calls+(ids [item]).length)
        (keys ++ ids [item]).length ∧ RecordAt t idx pos keys.length item ∧
      Known t (keys ++ ids [item]) := by
  have bound := keyOrder table.fit
  cases item with
  | message body =>
    obtain ⟨t,pt,lt,h⟩ := message p f text l r src ok
    rw [show ids [.message body] = [] from rfl,List.append_nil]
    exact ⟨t,pt.expand (Nat.le_refl _) bound (fun _ => rfl),lt,h,
      table.keep pt.patch (fieldSafe _ _) rfl bound⟩
  | call c =>
    have new : c.id ∉ keys := fun h =>
      (List.nodup_append.mp fresh).2.2 c.id h c.id (by exact List.mem_cons_self) rfl
    rw [show ids [.call c] = [c.id] from rfl,List.length_append,List.length_singleton] at limit
    obtain ⟨t,pt,lt,h,kt⟩ := parseCall p f text l r table src ok new limit
    rw [show ids [.call c] = [c.id] from rfl,List.length_append,List.length_singleton]
    exact ⟨t,pt,lt,h,kt⟩

end Parsing

end JobChannel.Controller
