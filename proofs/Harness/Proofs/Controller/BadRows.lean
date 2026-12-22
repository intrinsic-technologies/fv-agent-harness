import Harness.Proofs.Controller.BadItem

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

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

theorem trailing (p : Active img s 0x7ff) (l : Loop s size cnt idx pos calls seen)
    (src : Suffix s pos size raw) (extra : raw ≠ []) : BadRow img s := by
  have small := sizeLimit src.bound
  have endAt := src.endAt
  have nonempty : raw.length ≠ 0 := fun h => extra (List.length_eq_zero_iff.mp h)
  have lt : pos < size := by omega
  have ne : dword s 3 ≠ dword s 7 := by
    rw [subword l.offset (by omega),subword l.total small]
    exact beq_eq_false_iff_ne.mp (ne32 lt small)
  exact ⟨s,p,.nil _,.still rfl,.inr ne⟩

variable [StackModel σ] [Separate σ]

theorem checkRows {s : X86.State σ} {idx pos calls : Nat} {keys : List Bytes} {raw : Bytes}
    (p : Active img s 0x520) (f : parseCode.found img) (utf : utfCode.found img)
    (l : Loop s size cnt idx pos calls keys.length)
    (pending : idx < cnt) (fit : cnt ≤ 8) (tally : calls ≤ idx)
    (table : Known s keys) (src : Suffix s pos size raw)
    (limit : keys.length + (cnt-idx) ≤ 4096) (orig : keys.Nodup) :
    BadRow img s ∨ ∃ items : List Item,
      idx + items.length = cnt ∧ raw = items.flatMap Item.encode ∧
      items.all Item.valid = true ∧ (keys ++ ids items).Nodup := by
  rcases checkItem p f utf l pending fit tally table src (by omega) orig with
    bad | ⟨x,rest,rfl,ok,fresh⟩
  · exact .inl bad
  have inc := countOne x
  have room : (keys ++ ids [x]).length ≤ 4096 := by rw [List.length_append]; omega
  obtain ⟨a,pa,la,_,ka,sa,_⟩ := rowStep p f utf l pending fit tally table src ok fresh room
  by_cases last : idx+1 = cnt
  · rw [rowPC,ite_eq_left last] at pa
    by_cases empty : rest = []
    · subst rest
      exact .inr ⟨[x],last,rfl,by simp only [List.all_cons,ok,List.all_nil,Bool.and_self],fresh⟩
    exact .inl ((trailing pa.atEnd la sa empty).before pa)
  rw [rowPC,ite_eq_right last] at pa
  have space : (keys ++ ids [x]).length + (cnt-(idx+1)) ≤ 4096 := by
    rw [List.length_append]; omega
  rcases checkRows pa.atEnd f utf la (by omega) fit (by omega) ka sa space fresh with
    bad | ⟨items,num,bytes,valid,unique⟩
  · exact .inl (bad.before pa)
  refine .inr ⟨x::items,?_,?_,?_,?_⟩
  · rw [List.length_cons]; omega
  · rw [List.flatMap_cons,bytes]
  · rw [List.all_cons,ok,valid]; rfl
  · rw [headIds,← List.append_assoc]; exact unique
termination_by cnt-idx
decreasing_by omega

end Parsing

end JobChannel.Controller
