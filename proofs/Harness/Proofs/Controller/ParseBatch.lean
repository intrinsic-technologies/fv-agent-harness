import Harness.Proofs.Controller.ParseRow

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
variable [StackModel σ] [Separate σ]

theorem rows (f : parseCode.found img) (text : utfCode.found img)
    (p : Active img s 0x520) (l : Loop s size cnt idx pos calls keys.length)
    (table : Known s keys) (src : Suffix s pos size (batch.flatMap Item.encode))
    (more : idx < cnt) (count : idx+batch.length = cnt) (fit : cnt ≤ 8)
    (tally : calls ≤ idx) (ok : batch.all Item.valid = true)
    (fresh : (keys ++ ids batch).Nodup) (limit : (keys ++ ids batch).length ≤ 4096) :
    ∃ t, Flow img s t 0x7ff (arrays idx keys.length) ∧
      Loop t size cnt cnt size (calls+(ids batch).length) (keys ++ ids batch).length ∧
      Records t idx pos keys.length batch ∧ Known t (keys ++ ids batch) ∧
      octet t 15 = 1 := by
  induction batch generalizing s idx pos calls keys with
  | nil => simp only [List.length_nil,Nat.add_zero] at count; omega
  | cons x xs ih =>
    rw [List.flatMap_cons] at src
    rw [List.length_cons] at count
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨new,room,all,bound⟩ := prefixFacts fresh limit
    obtain ⟨a,pa,la,h,ka,sa,done⟩ := rowStep p f text l more fit tally table src ok.1 new room
    by_cases last : idx+1 = cnt
    · have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      have endAt := sa.endAt
      simp only [List.flatMap_nil,List.length_nil,Nat.add_zero] at endAt
      rw [rowPC,ite_eq_left last] at pa
      rw [last,endAt] at la
      exact ⟨a,pa,la,⟨h,trivial⟩,ka,done last⟩
    rw [rowPC,ite_eq_right last] at pa
    have inc := countOne x
    obtain ⟨t,pt,lt,hs,kt,flag⟩ := ih pa.atEnd la ka sa (by omega) (by omega)
      (by omega) ok.2 all bound
    have hi : idx < 8 := by omega
    have ht := h.keep pt.patch (arraySafe _ _) hi (Nat.le_refl _)
    have le := keyOrder (i := keys.length) (j := (keys ++ ids [x]).length)
      (by rw [List.length_append]; omega)
    have path := pa.join (pt.expand (rowOrder (Nat.le_succ idx)) le (fun _ => rfl))
    rw [List.length_append] at hs
    rw [headIds,← List.append_assoc,List.length_append,← Nat.add_assoc]
    exact ⟨t,path,lt,⟨ht,hs⟩,kt,flag⟩

end Parsing

end JobChannel.Controller
