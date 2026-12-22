import Harness.Proofs.ServiceDecodeToken

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
open Controller.UTF8
variable {bs xs ys tail pre acc r : Bytes} {ts us : Tokens} {k n : Nat} {b : UInt8}

theorem tokenShrinks {tok : Token} (ok : Provider.next k xs = some (tok,tail)) :
    tail.length < xs.length := by
  unfold Provider.next at ok
  split at ok
  all_goals first | (cases ok; simp only [List.length_cons] <;> omega) | skip
  · obtain ⟨⟨b,rest⟩,string,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨body,pad,e,_,_⟩ := quotePrefix string
    cases out
    rw [e,List.length_cons,List.length_append,List.length_cons,List.length_append]
    omega
  · dsimp only at ok
    split at ok <;> try contradiction
    next num =>
      have non : xs.takeWhile numberByte ≠ [] := by
        intro zero; rw [zero] at num; contradiction
      have eq : xs.takeWhile numberByte ++ xs.dropWhile numberByte = xs := List.takeWhile_append_dropWhile
      have len := congrArg List.length eq
      have pos := List.length_pos_iff.mpr non
      cases ok
      rw [List.length_append] at len; omega

theorem readTokens (p : Reads k bs ts) (fuel : bs.length < n) (acc : Tokens) :
    tokensAux k n bs acc = some (acc.reverse ++ ts) := by
  induction p generalizing acc n with
  | @endOfInput s w =>
    cases n with
    | zero => omega
    | succ n => simp [tokensAux,w]
  | @token s r tok more ne step _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      have lt := tokenShrinks step
      have le : (ws s).length ≤ s.length := (List.dropWhile_sublist whitespace).length_le
      have left : (ws s).isEmpty = false := by simpa using ne
      rw [tokensAux]; simp only [left,Bool.false_eq_true,ite_false,step]
      rw [ih (by omega) (tok::acc)]
      simp

theorem TokenSpan.lex (h : TokenSpan bs ts) : Provider.lex bs = some ts := by
  rw [Provider.lex,ite_eq_left h.utf,readTokens h.whole (by omega)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
