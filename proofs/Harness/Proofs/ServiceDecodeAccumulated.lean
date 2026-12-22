import Harness.Proofs.ServiceDecodeEnvelope

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

structure Acc (items : List Item) (seen : List Bytes) : Prop where
  count : items.length ≤ itemMax
  bytes : (serialize items).length ≤ replyMax
  valid : items.all Item.valid = true
  unique : (ids items).Nodup
  included : ∀ id ∈ ids items, id ∈ seen

theorem emptyAcc (seen : List Bytes) : Acc [] seen :=
  ⟨by decide,by decide,rfl,by simp [ids,commands],by simp [ids,commands]⟩

theorem Acc.complete (p : Acc items seen) (ne : items ≠ []) : ValidBatch [] items := by
  refine ⟨⟨List.length_pos_iff.mpr ne,p.count⟩,p.valid,p.unique,?_,p.bytes⟩
  simp [serialize]

theorem Acc.message (p : Acc items seen) (ok : Parts.fits items bs) (non : bs ≠ [])
    (max : bs.length ≤ 1048576) (txt : text bs = true) :
    Acc (items ++ [.message bs]) seen := by
  have eq : ids (items ++ [.message bs]) = ids items := by
    simp [ids,commands,List.filterMap_append,Item.asCall]
  have valid : Item.valid (.message bs) = true := by
    have sized : fits replyMax bs.length := ⟨List.length_pos_iff.mpr non,max⟩
    simp only [Item.valid,decide_eq_true sized,txt,Bool.and_self]
  refine ⟨?_,?_,?_,eq.symm ▸ p.unique,by rw [eq]; exact p.included⟩
  · rw [List.length_append]; exact ok.1
  · have size : added 0 [] bs = (Item.message bs).encode.length := by
      simp [added,Item.encode,Frame.bytes,Frame.header,le32]
    rw [batchLength,← size]; exact ok.2
  · simp [p.valid,valid]

theorem Acc.remembered (p : Acc items seen) (ok : remember tab i seen = some seen') :
    Acc items seen' := by
  unfold remember at ok
  split at ok
  · cases ok; exact p
  · split at ok
    · contradiction
    · split at ok
      · cases ok
        exact {p with included := fun id h => List.mem_append_left _ (p.included id h)}
      · contradiction

theorem Acc.call (p : Acc items seen) {c : Call} (ne : i ≠ 0)
    (id : (tab.row i).string = some c.id) (valid : c.valid = true)
    (ok : remember tab i seen = some seen') (count : items.length < 8)
    (fit : (serialize items).length + added i c.id c.args ≤ 1048576) :
    Acc (items ++ [.call c]) seen' := by
  rw [remember,ite_eq_right ne,id] at ok
  dsimp only at ok
  split at ok
  · next checked =>
    cases ok
    have eq : ids (items ++ [.call c]) = ids items ++ [c.id] := by
      simp [ids,commands,List.filterMap_append,Item.asCall]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [List.length_append]; exact count
    · rw [batchLength]
      have size : added i c.id c.args = (Item.call c).encode.length := by
        simp only [added,ite_eq_right ne,Item.encode,List.length_append,List.length_cons,
          List.length_nil,le32]; omega
      rwa [← size]
    · rw [List.all_append,p.valid]; simp [Item.valid,valid]
    · rw [eq,List.nodup_append]
      refine ⟨p.unique,by simp,?_⟩
      intro x hx y ex e
      have eqx := e.trans (List.mem_singleton.mp ex)
      subst x
      exact checked.2.2.2 ((List.mem_singleton.mp ex) ▸ p.included y hx)
    · rw [eq]
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp_left (p.included x))
  · contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
