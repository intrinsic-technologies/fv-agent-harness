import Harness.Proofs.ServiceDecodeDocLex

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Atom
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History

variable {bs xs ys tail pre rest : Bytes} {k n : Nat} {b : UInt8}
    {str : Option Bytes} {val : Value}

theorem cutASCII (valid : text (pre ++ rest) = true)
    (asc : ∀ c ∈ pre, c ≠ 0 ∧ c.toNat < 128) : text rest = true := by
  induction pre with
  | nil => exact valid
  | cons c cs ih =>
    have h := asc c (by simp)
    exact ih ((textSplit (xs := []) (ys := cs ++ rest) h.1 h.2).mp valid).2
      (fun d mem => asc d (List.mem_cons_of_mem c mem))

theorem padByte (w : ws pre = []) (mem : b ∈ pre) : whitespace b = true := by
  induction pre with
  | nil => contradiction
  | cons c cs ih =>
    have h := spaceHead w
    rcases List.mem_cons.mp mem with rfl|rest
    · exact h
    exact ih (by simpa [ws,h] using w) rest

theorem padSplit (valid : text xs = true) :
    ∃ pad, xs = pad ++ ws xs ∧ ws pad = [] ∧ text (ws xs) = true := by
  have eq : xs = xs.takeWhile whitespace ++ ws xs :=
    (List.takeWhile_append_dropWhile ..).symm
  refine ⟨_,eq,wsTaken xs,cutASCII (pre := xs.takeWhile whitespace) (by rw [← eq]; exact valid) ?_⟩
  intro c mem
  have ok := padByte (wsTaken xs) mem
  exact (show ∀ b : UInt8, whitespace b = true → b ≠ 0 ∧ b.toNat < 128 by decide +kernel) c ok

theorem consumed (eq : xs = pre ++ rest) (pos : pre ≠ []) :
    rest.length < xs.length ∧ xs.take (xs.length-rest.length) = pre ∧
      xs = xs.take (xs.length-rest.length) ++ rest := by
  have le : 0 < pre.length := List.length_pos_iff.mpr pos
  rw [eq,List.length_append,Nat.add_sub_cancel,List.take_left]
  exact ⟨by omega,rfl,rfl⟩

theorem scalar (eq : xs = pre ++ rest) (ok : text rest = true) (pos : pre ≠ [])
    (tag : Meaning k str val) (bound : 2 < k)
    (deep : ∀ d, Deep (d+1) val) (span : TokenSpan pre val.render) :
    Sound xs ⟨k,str,val,false,rest⟩ := by
  obtain ⟨short,take,split⟩ := consumed eq pos
  refine ⟨ok,short,split,tag,by simp,fun _ => ⟨deep,?_,?_,?_⟩⟩
  · dsimp only; rw [take]; exact span
  · intro bad; change k = 1 at bad; omega
  · intro bad; change k = 2 at bad; omega

theorem quotedSound (valid : text (34::xs) = true) (len : (34::xs).length ≤ n)
    (eq : quoteResult n (34::xs) = some (bs,rest)) :
    Sound (34::xs) ⟨3,some bs,.str bs,false,rest⟩ := by
  obtain ⟨pre,split,seg,suffix,utf⟩ := quoteSpan valid (by rw [List.length_cons] at len; omega) eq
  have pos : pre ≠ [] := by
    intro h
    subst pre
    have p := seg.whole
    cases p with
    | token more _ _ => exact more rfl
  refine scalar split suffix pos ⟨by decide,by simp,?_,by simp,by simp⟩
    (by decide) (fun _ => .str) ?_
  · intro v hv; cases hv; exact ⟨rfl,utf⟩
  · rw [Value.render]; exact .ofSegment seg

theorem numericSound (valid : text xs = true) (eq : Number.scan xs = some (k,n)) :
    Sound xs ⟨k,none,.num (xs.take n),false,ws (xs.drop n)⟩ := by
  obtain ⟨kind,pos,fit,ok,chars⟩ := Number.sound eq
  have bound : 2 < k := by omega
  have first : xs.take n ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take]; omega
  have after := cutASCII (pre := xs.take n) (rest := xs.drop n)
    (by rw [List.take_append_drop]; exact valid) (fun c mem =>
      (show ∀ b : UInt8, numberByte b = true → b ≠ 0 ∧ b.toNat < 128 by decide +kernel)
        c (chars c mem))
  obtain ⟨pad,split,w,suffix⟩ := padSplit after
  have whole : xs = (xs.take n ++ pad) ++ ws (xs.drop n) := by
    rw [List.append_assoc,← split,List.take_append_drop]
  have tag : Meaning k none (.num (xs.take n)) := by
    rcases kind with rfl|rfl <;> constructor <;> simp
  refine scalar whole suffix (by simp [first]) tag bound (fun _ => .num) ?_
  rw [Value.render]
  exact (TokenSpan.number ok chars).space w

theorem spell (eq : letters pre xs = some rest) : xs = pre ++ rest := by
  induction pre generalizing xs with
  | nil => cases eq; rfl
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [letters] at eq
      split at eq
      · subst x; rw [List.cons_append,ih eq]
      · contradiction

theorem literalSound (valid : text xs = true) (test : b = 102 ∨ b = 110 ∨ b = 116)
    (eq : letters (wordBytes b) xs = some rest) :
    Sound xs ⟨wordTag b,none,literalValue b,false,ws rest⟩ := by
  have split := spell eq
  have after := cutASCII (split ▸ valid : text (wordBytes b ++ rest) = true)
    (by rcases test with rfl|rfl|rfl <;> decide)
  obtain ⟨pad,parts,w,suffix⟩ := padSplit after
  have whole : xs = (wordBytes b ++ pad) ++ ws rest := by rw [List.append_assoc,← parts,split]
  have seg : Segment (wordBytes b) (literalValue b).render := by
    rcases test with rfl|rfl|rfl <;> simp [literalValue,wordBytes,Value.render] <;>
      exact ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩
  have tag : Meaning (wordTag b) none (literalValue b) := by
    rcases test with rfl|rfl|rfl <;> constructor <;> simp [wordTag,literalValue]
  have pos : wordBytes b ≠ [] := by rcases test with rfl|rfl|rfl <;> decide
  refine scalar whole suffix (by simp [pos]) tag (by rcases test with rfl|rfl|rfl <;> decide)
    (fun d => ?_) ((TokenSpan.ofSegment seg).space w)
  rcases test with rfl|rfl|rfl
  · exact .flag
  · exact .null
  · exact .flag

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Atom
