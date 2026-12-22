import Harness.Proofs.ServiceDecodeFamilyBase
import Harness.Proofs.ServiceDecodeToken
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
variable {raw bs xs ys rest tail key : Bytes} {ts us : Tokens} {v : Value}
  {a b d kind start j : Nat} {o : Atom.Output} {kids : List Kid} {child : Kid}

private theorem validSkip (valid : text xs = true) : text (ws xs) = true := by
  induction xs with
  | nil => exact valid
  | cons c cs ih =>
    cases w : whitespace c with
    | false => simpa only [ws,List.dropWhile_cons,w,Bool.false_eq_true,ite_false] using valid
    | true =>
      have ok : ∀ b : UInt8, whitespace b = true → b ≠ 0 ∧ b.toNat < 128 := by decide +kernel
      have tail := (textSplit (xs := []) (ys := cs) (ok c w).1 (ok c w).2).mp valid
      simpa only [ws,List.dropWhile_cons,w,ite_true] using ih tail.2

private theorem memberSpan {names : List Bytes} {n : Nat} (len : xs.length ≤ n)
    (valid : text xs = true) (parsed : Member.parse n names xs = some (key,tail)) :
    ∃ part, xs = part ++ tail ∧ Segment part [.str key,.colon] ∧ text tail = true ∧ key ∉ names := by
  unfold Member.parse at parsed
  obtain ⟨⟨k,post⟩,read,ok⟩ := Option.bind_eq_some_iff.mp parsed
  dsimp only [guard,Option.bind_eq_bind,Option.bind,Option.pure_def] at ok
  by_cases fresh : names.length < 128 ∧ k ∉ names
  case neg => rw [ite_eq_right fresh] at ok; contradiction
  rw [ite_eq_left fresh] at ok
  dsimp only at ok
  split at ok
  · rename_i more
    cases ok
    cases xs with
    | nil => contradiction
    | cons c cs =>
      have lead : c = 34 := by
        by_cases ne : c = 34
        · exact ne
        rw [quoteResult,ite_eq_right ne] at read
        contradiction
      subst c
      obtain ⟨pre,cut,sp,utf,_⟩ := quoteSpan valid (by rw [List.length_cons] at len; omega) read
      have colon : Segment [58] [.colon] :=
        ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩
      have validRest := (textSplit (xs := []) (c := 58) (ys := more) (by decide) (by decide)).mp utf
      refine ⟨pre ++ ([58] ++ more.takeWhile whitespace),?_,?_,validSkip validRest.2,fresh.2⟩
      · rw [cut,List.append_assoc,List.append_assoc,ws,List.takeWhile_append_dropWhile]; rfl
      · exact sp.append (colon.append (spacesOnly (wsTaken more)))
  · contradiction

private theorem prepareLabel (h : Family raw kind start kids j d)
    (pos : Position raw j xs)
    (pre : (if kind = 1 then Member.parse raw.length (kids.map Kid.key) (ws xs)
      else some ([],ws xs)) = some (key,tail)) :
    ∃ part, xs = part ++ tail ∧ Segment part (labelTokens kind key) ∧ text tail = true ∧
      (kind = 1 → (kids.map Kid.key ++ [key]).Nodup) := by
  have skip := validSkip pos.valid
  have pad := spacesOnly (wsTaken xs)
  have cut : xs = xs.takeWhile whitespace ++ ws xs := (List.takeWhile_append_dropWhile ..).symm
  by_cases obj : kind = 1
  · rw [ite_eq_left obj] at pre
    have := pos.len
    have := ws_len xs
    obtain ⟨part,eq,span,valid,new⟩ := memberSpan (by omega) skip pre
    refine ⟨xs.takeWhile whitespace ++ part,?_,?_,valid,?_⟩
    · rw [eq,← List.append_assoc] at cut
      exact cut
    · rw [labelTokens,ite_eq_left obj]
      exact pad.append span
    · intro _
      rw [List.nodup_append]
      refine ⟨h.keys obj,by simp,?_⟩
      intro x mem y same eq
      cases List.mem_singleton.mp same
      exact new (eq ▸ mem)
  · rw [ite_eq_right obj] at pre
    cases pre
    exact ⟨_,cut,by rw [labelTokens,ite_eq_right obj]; exact pad,skip,fun e => (obj e).elim⟩

theorem Family.prepare (h : Family raw kind start kids j d) (_k : kind = 1 ∨ kind = 2)
    (pos : Position raw j xs)
    (pre : (if kind = 1 then Member.parse raw.length (kids.map Kid.key) (ws xs)
      else some ([],ws xs)) = some (key,tail)) :
    j ≤ raw.length-tail.length ∧ Position raw (raw.length-tail.length) tail ∧
      Before raw kind start kids key (raw.length-tail.length) d := by
  obtain ⟨part,cut,seg,valid,keys⟩ := prepareLabel h pos pre
  have next := pos.advance cut valid
  have endEq : raw.length-tail.length = j+part.length := by have := next.len; omega
  rw [endEq]
  refine ⟨by omega,next,Nat.le_trans h.le (by omega),?_,keys,h.deep⟩
  have bytes : slice raw j (j+part.length) = part := by
    rw [slice,pos.suffix,cut,Nat.add_sub_cancel_left,List.take_left]
  rw [← slice_join raw h.le (Nat.le_add_right j part.length),bytes]
  exact h.tokens.append seg

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
