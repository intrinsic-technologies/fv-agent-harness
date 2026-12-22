import Harness.Proofs.ServiceDecodeFamilyBase
import Harness.Proofs.ServiceDecodeLex
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
variable {raw bs xs ys rest tail key : Bytes} {ts us : Tokens} {v : Value}
  {a b d kind start j : Nat} {o : Atom.Output} {kids : List Kid} {child : Kid}

variable {c : UInt8} {tok : Token}

theorem Before.punct (h : Before raw kind start kids child.key child.start d)
    (ok : Leaf raw child.start child.stop child.value d) (lt : child.start < child.stop)
    (pos : Position raw child.stop xs) (endAt : ws xs = c :: tail)
    (sep : Segment [c] [tok]) (stop : numberByte c = false) :
    Segment (slice raw start (skip child.stop xs+1))
      (prefixTokens kind kids ++ childTokens kind child ++ [tok]) := by
  obtain ⟨pad,cut,w,_⟩ := Atom.padSplit pos.valid
  rw [endAt] at cut
  have n : skip child.stop xs = child.stop + pad.length := by
    have eq := congrArg List.length cut
    rw [List.length_append] at eq
    unfold skip; rw [endAt]; omega
  have joined := ok.tokens.prepend h.tokens
  rw [slice_join _ h.le (Nat.le_of_lt lt)] at joined
  have joined := (joined.space w).finish sep (by simp) (by simpa using stop)
  have whole : slice raw start (skip child.stop xs+1) =
      slice raw start child.stop ++ (pad ++ [c]) := by
    rw [← slice_join raw (Nat.le_trans h.le (Nat.le_of_lt lt)) (by omega)]
    congr 1
    rw [slice,pos.suffix,n,cut,show child.stop + pad.length + 1 - child.stop =
      pad.length + 1 by omega,List.take_add,List.take_left,List.drop_left]
    rfl
  rw [whole]
  simpa only [childTokens,List.append_assoc] using joined

theorem Before.more (h : Before raw kind start kids child.key child.start d)
    (_k : kind = 1 ∨ kind = 2)
    (ok : Leaf raw child.start child.stop child.value d) (lt : child.start < child.stop)
    (pos : Position raw child.stop xs) (comma : ws xs = 44::tail) :
    Family raw kind start (kids ++ [child]) (skip child.stop xs+1) d := by
  have := h.le
  have := ws_len xs
  refine ⟨by unfold skip; omega,?_,?_,?_⟩
  · simpa only [prefixTokens,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.cons_append,List.append_assoc] using
      h.punct ok lt pos comma Segment.comma (by decide)
  · intro eq; simpa using h.keys eq
  · intro r hr
    rcases List.mem_append.mp hr with left|right
    · exact h.deep r left
    · obtain rfl := List.mem_singleton.mp right; exact ok.deep

theorem Leaf.document (h : Leaf raw a b v 64) (pos : Position raw b xs)
    (head : ws (raw.take a) = []) (stop : ws xs = []) : Provider.document raw = some v := by
  have bound : a ≤ b := by
    apply Classical.byContradiction
    intro bad
    have tokens := h.tokens.whole
    rw [slice,Nat.sub_eq_zero_of_le (by omega),List.take_zero] at tokens
    have empty := tokens.unique (.endOfInput rfl)
    cases v <;> simp only [Value.render] at empty <;> contradiction
  have p := (h.tokens.prepend (spacesOnly head)).space stop
  rw [List.nil_append,← pos.suffix,slice,← List.take_add (l := raw) (i := a) (j := b-a),
    Nat.add_sub_of_le bound,List.take_append_drop] at p
  exact h.deep.document p

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
