import Harness.Proofs.Controller.ParseOne
import Harness.Proofs.Controller.ParseAdvance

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
theorem prefixFacts (h : (keys ++ ids (item :: todo)).Nodup)
    (k : (keys ++ ids (item :: todo)).length ≤ 4096) :
    (keys ++ ids [item]).Nodup ∧ (keys ++ ids [item]).length ≤ 4096 ∧
      ((keys ++ ids [item]) ++ ids todo).Nodup ∧
      ((keys ++ ids [item]) ++ ids todo).length ≤ 4096 := by
  rw [headIds,← List.append_assoc] at h k
  refine ⟨(List.nodup_append.mp h).1,?_,h,k⟩
  rw [List.length_append] at k
  omega

variable [StackModel σ] [Separate σ]

theorem rowStep (p : Active img s 0x520) (f : parseCode.found img) (text : utfCode.found img)
    (l : Loop s size cnt idx pos calls keys.length) (more : idx < cnt)
    (fit : cnt ≤ 8) (tally : calls ≤ idx) (table : Known s keys)
    (src : Suffix s pos size (item.encode ++ rest)) (ok : item.valid = true)
    (fresh : (keys ++ ids [item]).Nodup) (limit : (keys ++ ids [item]).length ≤ 4096) :
    ∃ t, Flow img s t (rowPC (idx+1) cnt) (arrays idx keys.length) ∧
      Loop t size cnt (idx+1) (pos+item.encode.length) (calls+(ids [item]).length)
        (keys ++ ids [item]).length ∧ RecordAt t idx pos keys.length item ∧
      Known t (keys ++ ids [item]) ∧ Suffix t (pos+item.encode.length) size rest ∧
      (idx+1 = cnt → octet t 15 = 1) := by
  have endAt := src.endAt
  rw [List.length_append] at endAt
  have ne := hasTag item
  have r : InBounds size cnt idx pos calls keys.length :=
    ⟨src.bound,fit,more,by omega,tally,table.fit⟩
  obtain ⟨a,pa,la,h,ka⟩ := one p f text l r table src ok fresh limit
  obtain ⟨t,pt,active,lt,last⟩ := advance pa.atEnd f la more fit
  have all := pa.join ⟨active,.parser pt.encoded,.still pt.mem⟩
  have ht := h.keep (.still pt.mem) localSafe r.limit (rowOrder (i := idx+1) r.limit)
  exact ⟨t,all,lt,ht,ka.same pt.mem,src.cut.move all.patch (arraySafe _ _),last⟩

end Parsing

end JobChannel.Controller
