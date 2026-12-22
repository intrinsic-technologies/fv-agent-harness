import Kernel.Proofs.Memory
import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {m : Ram} {a : Nat} {data : ByteArray}

private def readByte (m : Ram) (a i : Nat) (b : ByteArray) :
    Option (ForInStep ByteArray) := do
  let v ← m[BitVec.ofNat 64 (a+i)]?
  return .yield (b.push v)

theorem readBytes_eq (h : ∀ i < data.size, peek m (BitVec.ofNat 64 (a+i)) = some data[i]!) :
    readBytes m a data.size = some data := by
  have go (xs : List Nat) (b : ByteArray) (sub : ∀ x ∈ xs, x < data.size) :
      ∃ r, forIn xs b (readByte m a) = some r ∧
        r.data.toList = b.data.toList ++ xs.map (fun i => data[i]!) := by
    induction xs generalizing b with
    | nil => exact ⟨b,rfl,by simp⟩
    | cons x xs ih =>
      obtain ⟨r,rd,eq⟩ := ih (b.push data[x]!) (fun i hi => sub _ (.tail _ hi))
      refine ⟨r,?_,?_⟩
      · have step : readByte m a x b = some (.yield (b.push data[x]!)) := by
          unfold readByte
          rw [show m[BitVec.ofNat 64 (a+x)]? = some data[x]! from h _ (sub _ (.head _))]
          rfl
        rw [List.forIn_cons,step]
        exact rd
      · rw [eq,ByteArray.data_push,Array.toList_push,List.append_assoc]
        rfl
  obtain ⟨r,rd,eq⟩ := go (List.range data.size) (ByteArray.emptyWithCapacity data.size)
    (fun _ hi => List.mem_range.mp hi)
  have same : r = data := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [eq]
    change (List.range data.size).map (fun i => data[i]!) = _
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,Array.length_toList]
      rfl
    · intro i hi _
      rw [List.length_map,List.length_range] at hi
      rw [List.getElem_map,List.getElem_range,Array.getElem_toList,getElem!_pos data i hi]
      rfl
  subst r
  simp only [readBytes,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range',bind_pure]
  exact rd

end Kernel.Proofs.Direct.NicBar
