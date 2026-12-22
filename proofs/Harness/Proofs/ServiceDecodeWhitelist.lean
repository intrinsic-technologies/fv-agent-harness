import Harness.Proofs.ServiceDecodeObjectSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

theorem nestedFields (nested : i ≠ 1) (ok : reduce i f ms = some g) :
    (∀ k, f.bits.getLsbD k = true → g.bits.getLsbD k = true) ∧
    ∀ v ∈ ms, ∃ k, k < 20 ∧ v.name = key k ∧ g.bits.getLsbD k = true := by
  induction ms generalizing f with
  | nil =>
    rw [reduce] at ok
    cases ok
    exact ⟨fun _ e => e,by simp⟩
  | cons v tail ih =>
    rw [reduce] at ok
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨keep,other⟩ := ih rest
    let j := search key v.name 20 0
    change Fields.select i j f v = some a at ha
    have le : j ≤ 20 := (searchBound key v.name 20 0).2
    have ne : j ≠ 20 := by
      intro e; simp [Fields.select,e,nested] at ha
    simp only [Fields.select,ne,nested,false_and,ite_false] at ha
    cases ha
    refine ⟨fun k h => keep k ?_,?_⟩
    · simp only [put,BitVec.getLsbD_or,h,Bool.true_or]
    · intro m hm
      rcases List.mem_cons.mp hm with rfl|mem
      · refine ⟨j,by omega,(searchKey (by omega : j < 20)).mp rfl,keep j ?_⟩
        have bit : (BitVec.twoPow 32 j).getLsbD j = true :=
          (show ∀ k : Fin 20, (BitVec.twoPow 32 k.val).getLsbD k.val = true by decide +kernel)
            ⟨j,by omega⟩
        simp only [put,BitVec.getLsbD_or,bit,Bool.or_true]
      · exact other m mem

theorem Object.allowed (h : Object tab tree i f ms) (nested : i ≠ 1)
    {mask flag : BitVec 32} {names : List String} (bits : f.bits &&& mask = flag)
    (policy : ∀ k : Fin 20, mask.getLsbD k.val = flag.getLsbD k.val →
      (names.map literal).contains (key k.val) = true) :
    Provider.allowed (objectFields tree ms) names = true := by
  rw [Provider.allowed,List.all_eq_true]
  intro kv member
  obtain ⟨m,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨k,lt,eq,set⟩ := (nestedFields nested h.done).2 m mem
  have bit := congrArg (fun b : BitVec 32 => b.getLsbD k) bits
  simp only [BitVec.getLsbD_and,set,Bool.true_and] at bit
  dsimp only
  rw [eq]; exact policy ⟨k,lt⟩ bit

theorem Object.callNames (h : Object tab tree i f ms) (nested : i ≠ 1)
    (bits : f.bits &&& 0xfffffdde = 0x1c000) :
    Provider.allowed (objectFields tree ms) ["type","status","id","call_id","name","arguments"] = true :=
  h.allowed nested bits (by decide +kernel)

theorem Object.messageNames (h : Object tab tree i f ms) (nested : i ≠ 1)
    (bits : f.bits &&& 0xfffffdde = 0xc00) :
    Provider.allowed (objectFields tree ms) ["type","status","id","role","content"] = true :=
  h.allowed nested bits (by decide +kernel)

theorem Object.reasonNames (h : Object tab tree i f ms) (nested : i ≠ 1)
    (bits : f.bits &&& 0xffffc5de = 0) :
    Provider.allowed (objectFields tree ms)
      ["type","status","id","summary","content","encrypted_content"] = true :=
  h.allowed nested bits (by decide +kernel)

theorem Object.outputNames (h : Object tab tree i f ms) (nested : i ≠ 1)
    (bits : Parts.allowed true f) :
    Provider.allowed (objectFields tree ms) ["type","text","annotations","logprobs"] = true :=
  h.allowed nested bits.2 (by decide +kernel)

theorem Object.asideNames (h : Object tab tree i f ms) (nested : i ≠ 1)
    (bits : Parts.allowed false f) :
    Provider.allowed (objectFields tree ms) ["type","text"] = true :=
  h.allowed nested bits.2 (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
