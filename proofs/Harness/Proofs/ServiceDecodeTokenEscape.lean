import Harness.Proofs.ServiceDecodeTokenSpan

set_option autoImplicit false
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
open Controller.UTF8
variable {bs xs ys tail pre acc r : Bytes} {ts us : Tokens} {k n : Nat} {b : UInt8}

theorem unitPrefix (h : codeUnit xs = some (k,tail)) :
    ∃ xs', xs = xs' ++ tail ∧ ∀ r, codeUnit (xs' ++ r) = some (k,r) := by
  match xs with
  | a::b::c::d::rest =>
    simp only [codeUnit] at h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨[a,b,c,d],rfl,fun r => ?_⟩
    simp [codeUnit,hv,hw,hy,hz]
  | [] | [_] | [_,_] | [_,_,_] => contradiction

theorem unicodePrefix (h : unicode xs = some (bs,tail)) :
    ∃ xs', xs = xs' ++ tail ∧ ∀ r, unicode (xs' ++ r) = some (bs,r) := by
  unfold unicode at h
  obtain ⟨⟨v,rest⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pre,start,hpre⟩ := unitPrefix hv
  rw [start]
  dsimp only at h
  split at h <;> try contradiction
  next ok =>
    split at h
    · next pair =>
      split at h <;> try contradiction
      next ys =>
        obtain ⟨⟨w,rest⟩,hw,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨suffix,eq,hsuffix⟩ := unitPrefix hw
        dsimp only at h
        split at h <;> try contradiction
        next good =>
          obtain ⟨eg,et⟩ := Prod.mk.inj (Option.some.inj h)
          rw [← et,← eg]
          refine ⟨pre ++ 92::117::suffix,?_,fun r => ?_⟩
          · simp only [eq,List.append_assoc,List.cons_append]
          · simp only [List.append_assoc,List.cons_append,unicode,hpre,Option.bind_eq_bind,
              Option.bind_some,ite_eq_right ok,ite_eq_left pair,hsuffix,ite_eq_left good]
            rfl
    · next single =>
      cases h
      refine ⟨pre,rfl,fun r => ?_⟩
      simp only [unicode,hpre,Option.bind_eq_bind,Option.bind_some,ite_eq_right ok,ite_eq_right single]
      rfl

theorem escapedPrefix (h : escaped xs = some (bs,tail)) :
    ∃ xs', xs = xs' ++ tail ∧ ∀ r, escaped (xs' ++ r) = some (bs,r) := by
  unfold escaped at h
  split at h
  all_goals try contradiction
  all_goals first
    | (obtain ⟨pre,rfl,ok⟩ := unicodePrefix h; exact ⟨117::pre,rfl,ok⟩)
    | (cases h; refine ⟨[_],rfl,fun r => rfl⟩)

theorem wsTaken (xs : Bytes) : ws (xs.takeWhile whitespace) = [] := by
  induction xs with
  | nil => rfl
  | cons c cs ih => cases e : whitespace c <;> simp [ws,e] at ih ⊢ <;> assumption

theorem quotePrefix (h : quotedTail k xs acc = some (bs,tail)) :
    ∃ body pad, xs = body ++ 34 :: (pad ++ tail) ∧ ws pad = [] ∧
      ∀ n > body.length, ∀ rest, quotedTail n (body ++ 34 :: rest) acc = some (bs,ws rest) := by
  induction k generalizing xs acc with
  | zero => contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons c cs =>
      by_cases last : c = 34
      · subst c
        change some (acc.reverse,ws cs) = some (bs,tail) at h
        cases h
        refine ⟨[],cs.takeWhile whitespace,?_,?_,?_⟩
        · rw [ws,List.takeWhile_append_dropWhile]; rfl
        · exact wsTaken cs
        · intro n lt rest; cases n with | zero => contradiction | succ => rfl
      by_cases slash : c = 92
      · subst c
        simp only [quotedTail] at h
        split at h <;> try contradiction
        next bytes ys e =>
          obtain ⟨pre,eq,read⟩ := escapedPrefix e
          obtain ⟨body,pad,splitBody,w,more⟩ := ih h
          refine ⟨92 :: (pre ++ body),pad,?_,w,?_⟩
          · simp only [eq,splitBody,List.cons_append,List.append_assoc]
          · intro n lt rest
            rw [List.length_cons,List.length_append] at lt
            cases n with
            | zero => omega
            | succ n =>
              rw [List.cons_append,List.append_assoc,quotedTail,read]
              exact more n (by omega) rest
      simp only [quotedTail] at h
      split at h <;> try contradiction
      next valid =>
        obtain ⟨body,pad,eq,w,more⟩ := ih h
        refine ⟨c::body,pad,by rw [List.cons_append,eq],w,?_⟩
        intro n lt rest
        rw [List.length_cons] at lt
        cases n with
        | zero => omega
        | succ n =>
          simp only [List.cons_append,quotedTail,ite_eq_right valid]
          exact more n (by omega) rest

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
