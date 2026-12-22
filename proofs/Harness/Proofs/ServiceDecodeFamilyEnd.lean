import Harness.Proofs.ServiceDecodeFamilyTokens
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
variable {raw bs xs ys rest tail key : Bytes} {ts us : Tokens} {v : Value}
  {a b d kind start j : Nat} {o : Atom.Output} {kids : List Kid} {child : Kid}

private theorem snocJoin (f : Kid → Tokens) (children : List Kid) (last : Kid) :
    join ((children ++ [last]).map f) =
      children.flatMap (fun r => f r ++ [.comma]) ++ f last := by
  induction children with
  | nil => simp [join]
  | cons r rs ih =>
    have eq : join (f r :: (rs ++ [last]).map f) =
        f r ++ .comma :: join ((rs ++ [last]).map f) := by cases rs <;> simp [join]
    rw [List.cons_append,List.map_cons,eq,ih,List.flatMap_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

def closer (kind : Nat) : Token := if kind = 1 then .rightObj else .rightArr

private theorem renderLast (kind : Nat) (kids : List Kid) (child : Kid) :
    (containerValue kind (kids ++ [child])).render =
      prefixTokens kind kids ++ childTokens kind child ++ [closer kind] := by
  by_cases one : kind = 1
  · rw [containerValue,ite_eq_left one,objectValue,Value.render,List.map_map,snocJoin]
    simp only [prefixTokens,Atom.opener,childTokens,labelTokens,closer,one,ite_true,
      Function.comp_apply,List.cons_append,List.nil_append,List.append_assoc]
  · rw [containerValue,ite_eq_right one,Value.render,List.map_map,snocJoin]
    simp only [prefixTokens,Atom.opener,childTokens,labelTokens,closer,one,ite_false,
      Function.comp_apply,List.cons_append,List.nil_append,List.append_assoc]

theorem Before.finish (h : Before raw kind start kids child.key child.start d)
    (k : kind = 1 ∨ kind = 2)
    (ok : Leaf raw child.start child.stop child.value d) (lt : child.start < child.stop)
    (pos : Position raw child.stop xs) (endAt : ws xs = Close.delimiter kind :: tail) :
    Leaf raw start (skip child.stop xs+1) (containerValue kind (kids ++ [child])) (d+1) ∧
      (kind = 1 → ((kids ++ [child]).map Kid.key).Nodup ∧
        Segment (slice raw start (skip child.stop xs+1))
          (containerValue kind (kids ++ [child])).render) := by
  have children : ∀ r ∈ kids ++ [child], Deep d r.value := by
    intro r hr
    rcases List.mem_append.mp hr with h1|h2
    · exact h.deep r h1
    obtain rfl := List.mem_singleton.mp h2
    exact ok.deep
  have unique : kind = 1 → ((kids ++ [child]).map Kid.key).Nodup := by
    intro one; simpa using h.keys one
  have endToken : Segment [Close.delimiter kind] [closer kind] := by
    rcases k with rfl|rfl <;> exact ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩
  have span := h.punct ok lt pos endAt endToken (by rcases k with rfl|rfl <;> decide)
  rw [← renderLast] at span
  refine ⟨⟨.ofSegment span,?_⟩,fun eq => ⟨unique eq,span⟩⟩
  unfold containerValue
  split
  next eq =>
    unfold objectValue
    refine .obj ?_ ?_
    · rw [List.map_map]; exact unique eq
    · intro kv mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact children r hr
  next =>
    refine .arr ?_
    intro x mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact children r hr

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
