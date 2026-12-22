import Harness.Proofs.ServiceDecodeQuoteProvider

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
open Controller.UTF8
variable {bs xs ys tail pre acc r : Bytes} {ts us : Tokens} {k n : Nat} {b : UInt8}

structure TokenSpan (bs : Bytes) (ts : Tokens) : Prop where
  utf : text bs = true
  reads : ∀ n ≥ bs.length, ∀ tail us, (∀ b ∈ tail.head?, numberByte b = false) →
    Reads n tail us → Reads n (bs ++ tail) (ts ++ us)

theorem TokenSpan.ofSegment (p : Segment bs ts) : TokenSpan bs ts :=
  ⟨p.utf,fun n le tail us _ => p.reads n le tail us⟩

theorem TokenSpan.prepend (p : TokenSpan bs ts) (q : Segment xs us) :
    TokenSpan (xs ++ bs) (us ++ ts) := by
  refine ⟨textAppend q.utf p.utf,?_⟩
  intro budget le rest vs guard reads
  rw [List.length_append] at le
  rw [List.append_assoc,List.append_assoc]
  exact q.reads budget (by omega) _ _ (p.reads budget (by omega) _ _ guard reads)

theorem TokenSpan.finish (p : TokenSpan bs ts) (q : Segment xs us) (ne : xs ≠ [])
    (ok : ∀ b ∈ xs.head?, numberByte b = false) : Segment (bs ++ xs) (ts ++ us) := by
  refine ⟨textAppend p.utf q.utf,?_⟩
  intro budget le rest vs reads
  rw [List.length_append] at le
  rw [List.append_assoc,List.append_assoc]
  exact p.reads budget (by omega) _ _ (by cases xs with | nil => contradiction | cons => exact ok)
    (q.reads budget (by omega) _ _ reads)

theorem TokenSpan.whole (p : TokenSpan bs ts) : Reads bs.length bs ts := by
  simpa only [List.append_nil] using
    p.reads bs.length (Nat.le_refl _) [] [] (by simp) (.endOfInput rfl)

theorem wsAppend (w : ws xs = []) (tail : Bytes) : ws (xs ++ tail) = ws tail := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases e : whitespace c <;> simp [ws,e] at w
    simpa [ws,e] using ih w

theorem readsSame (w : ws xs = ws ys) (r : Reads k xs ts) : Reads k ys ts := by
  cases r with
  | endOfInput empty => exact .endOfInput (w.symm.trans empty)
  | token more first rest => exact .token (by rw [← w]; assumption) (by rw [← w]; exact first) rest

theorem spaceHead (w : ws (b::xs) = []) : whitespace b = true := by
  cases e : whitespace b
  · simp [ws,e] at w
  · rfl

theorem spacesOnly (w : ws bs = []) : Segment bs [] := by
  refine ⟨?_,fun _ _ tail _ r => readsSame (wsAppend w tail).symm r⟩
  induction bs with
  | nil => rfl
  | cons c xs ih =>
    have h := spaceHead w
    have ok : text [c] = true :=
      (show ∀ u : UInt8, whitespace u = true → text [u] = true by decide +kernel) c h
    exact textAppend ok (ih (by simpa [ws,h] using w))

theorem TokenSpan.space (p : TokenSpan bs ts) (w : ws xs = []) : TokenSpan (bs ++ xs) ts := by
  cases xs with
  | nil => simpa using p
  | cons c xs =>
    have e := (show ∀ u : UInt8, whitespace u = true → numberByte u = false by decide +kernel)
      c (spaceHead w)
    simpa using TokenSpan.ofSegment (p.finish (spacesOnly w) (by simp) (by simpa))

theorem digitsAppend (chars : ∀ b ∈ bs, numberByte b = true)
    (end_ : ∀ b ∈ tail.head?, numberByte b = false) :
    (bs ++ tail).takeWhile numberByte = bs ∧ (bs ++ tail).dropWhile numberByte = tail := by
  induction bs with
  | nil =>
    cases tail with
    | nil => exact ⟨rfl,rfl⟩
    | cons c cs => simp [end_ c (by simp)]
  | cons c cs ih =>
    obtain ⟨first,last⟩ := ih (fun b mem => chars b (List.mem_cons_of_mem c mem))
    simp [chars c (by simp),first,last]

theorem TokenSpan.number (ok : Provider.number bs = true)
    (chars : ∀ b ∈ bs, numberByte b = true) : TokenSpan bs [.num bs] := by
  refine ⟨?_,?_⟩
  · clear ok
    induction bs with
    | nil => rfl
    | cons c cs ih =>
      have utf := (show ∀ u : UInt8, numberByte u = true → text [u] = true by decide +kernel)
        c (chars c (by simp))
      exact textAppend utf (ih (fun b mem => chars b (List.mem_cons_of_mem c mem)))
  intro budget _ tail us end_ reads
  obtain ⟨take,drop⟩ := digitsAppend chars end_
  cases bs with
  | nil => contradiction
  | cons c cs =>
    have h := chars c (by simp)
    have stop : whitespace c = false :=
      (show ∀ u : UInt8, numberByte u = true → whitespace u = false by decide +kernel) c h
    have eq : ws ((c::cs) ++ tail) = c :: (cs ++ tail) := by simp [ws,stop]
    refine .token (by rw [eq]; simp) ?_ reads
    rw [eq]
    rw [List.cons_append] at take drop
    rw [Provider.next]
    · simp only [take,drop,ok,ite_true]
    all_goals
      intro _ eq
      rw [(List.cons.inj eq).1] at h
      contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
