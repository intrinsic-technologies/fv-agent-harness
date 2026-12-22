import Harness.Spec.Channel.Provider.Lex

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
open _root_.JobChannel.Harness
open Provider (digitByte)
variable {xs ys zs ds : Bytes} {n k : Nat} {neg nz frac : Bool} {c : UInt8}

abbrev Piece := Option (Nat × Bytes)

def width (xs : Bytes) : Nat := (xs.takeWhile digitByte).length
def rest (xs : Bytes) : Bytes := xs.dropWhile digitByte

def expDigits (xs : Bytes) : Piece :=
  if width xs = 0 then none else some (6, rest xs)

def expSign (xs : Bytes) : Piece :=
  if xs.head? = some 45 ∨ xs.head? = some 43 then expDigits xs.tail else expDigits xs

def plain (neg nz : Bool) (n : Nat) (xs : Bytes) : Piece :=
  if n ≤ 4300 then some (if neg && nz then 6 else 5, xs) else none

def power (neg nz : Bool) (n : Nat) (frac : Bool) (xs : Bytes) : Piece :=
  if xs.head? = some 69 ∨ xs.head? = some 101 then expSign xs.tail
  else if frac then some (6, xs) else plain neg nz n xs

def decimal (neg nz : Bool) (n : Nat) (xs : Bytes) : Piece :=
  if xs.head? = some 46 then
    if width xs.tail = 0 then none else power neg nz n true (rest xs.tail)
  else power neg nz n false xs

def whole (neg : Bool) (xs : Bytes) : Piece :=
  if xs.head? = some 48 then decimal neg false 1 xs.tail
  else if width xs = 0 then none else decimal neg true (width xs) (rest xs)

def parse (xs : Bytes) : Piece :=
  if xs.head? = some 45 then whole true xs.tail else whole false xs

def scan (xs : Bytes) : Option (Nat × Nat) :=
  (parse xs).map fun (k,ys) => (k,xs.length - ys.length)

theorem splitDigits (xs : Bytes) : xs.takeWhile digitByte ++ rest xs = xs :=
  List.takeWhile_append_dropWhile ..

theorem widths (xs : Bytes) : width xs + (rest xs).length = xs.length := by
  simpa only [List.length_append,width] using congrArg List.length (splitDigits xs)

private def Chars (xs : Bytes) := ∀ b ∈ xs, Provider.numberByte b = true

private theorem Chars.prepend (ok : Chars xs) (h : Provider.numberByte c = true) :
    Chars (c :: xs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|m
  · exact h
  · exact ok _ m

private theorem Chars.append (left : Chars xs) (right : Chars ys) : Chars (xs ++ ys) :=
  fun b hb => (List.mem_append.mp hb).elim (left b) (right b)

private def EndDigits (ys : Bytes) := ys.dropWhile digitByte = ys

private theorem prefixDigits (h : width xs ≠ 0) :
    ∃ c ds, xs = (c :: ds) ++ rest xs ∧ digitByte c = true ∧ Chars (c :: ds) ∧
      ∀ ys, EndDigits ys → Provider.digits ((c :: ds) ++ ys) = some ys := by
  have all : ∀ x ∈ xs.takeWhile digitByte, digitByte x = true := by
    clear h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases d : digitByte x = true
      · simp only [List.takeWhile,d]
        intro b hb
        exact (List.mem_cons.mp hb).elim (fun e => e.symm ▸ d) (ih b)
      · simp [List.takeWhile,d]
  have eq := splitDigits xs
  unfold width at h
  generalize xs.takeWhile digitByte = zs at eq h all
  cases zs with
  | nil => contradiction
  | cons c ds =>
    have d := all c List.mem_cons_self
    refine ⟨c,ds,eq.symm,d,fun b hb => by simp [Provider.numberByte,all b hb],?_⟩
    intro ys stop
    have drop : (ds ++ ys).dropWhile digitByte = ys := by
      clear eq h
      induction ds with
      | nil => exact stop
      | cons b bs ih =>
        have head := all b (by simp)
        have tail := ih (fun x hx => all x (by rcases List.mem_cons.mp hx with rfl|hmem <;> simp_all))
        simp [head,tail]
    simp [Provider.digits,d,drop]

private theorem expValid (h : expDigits xs = some (k,ys)) :
    k = 6 ∧ ∃ c ds, xs = (c :: ds) ++ ys ∧ digitByte c = true ∧
      Chars (c :: ds) ∧ Provider.digits (c :: ds) = some [] := by
  unfold expDigits at h
  split at h
  · contradiction
  rename_i pos
  cases h
  obtain ⟨b,bs,eq,d,ok,done⟩ := prefixDigits pos
  exact ⟨rfl,b,bs,eq,d,ok,by simpa using done [] rfl⟩

private theorem signValid (h : expSign xs = some (k,ys)) :
    k = 6 ∧ ∃ ds, xs = ds ++ ys ∧ Chars ds ∧
      Provider.exponent (69 :: ds) = some [] ∧ Provider.exponent (101 :: ds) = some [] := by
  cases xs with
  | nil => simp [expSign,expDigits,width] at h
  | cons c cs =>
    simp only [expSign,List.head?_cons,Option.some.injEq,List.tail_cons] at h
    split at h
    · rename_i s
      obtain ⟨eq,b,bs,r,d,ok,done⟩ := expValid h
      rcases s with rfl|rfl
      · exact ⟨eq,45 :: b :: bs,by rw [r]; rfl,ok.prepend (by decide),done,done⟩
      · exact ⟨eq,43 :: b :: bs,by rw [r]; rfl,ok.prepend (by decide),done,done⟩
    · obtain ⟨eq,b,bs,r,d,ok,done⟩ := expValid h
      have a : b ≠ 43 := by intro e; subst b; contradiction
      have z : b ≠ 45 := by intro e; subst b; contradiction
      exact ⟨eq,_,r,ok,by simp [Provider.exponent,a,z,done],by simp [Provider.exponent,a,z,done]⟩

private theorem powerValid (h : power neg nz n frac xs = some (k,ys)) :
    (k = 5 ∨ k = 6) ∧ ∃ ds, xs = ds ++ ys ∧ Chars ds ∧ EndDigits ds ∧
      Provider.fraction ds = some ds ∧ Provider.exponent ds = some [] := by
  unfold power at h
  split at h
  · rename_i start
    cases xs with
    | nil => simp at start
    | cons b bs =>
      obtain ⟨eq,ds,r,ok,e,E⟩ := signValid h
      simp only [List.head?_cons,Option.some.injEq] at start
      change bs = _ at r
      rcases start with rfl|rfl
      · exact ⟨.inr eq,69 :: ds,by rw [r]; rfl,ok.prepend (by decide),rfl,rfl,e⟩
      · exact ⟨.inr eq,101 :: ds,by rw [r]; rfl,ok.prepend (by decide),rfl,rfl,E⟩
  · have z : xs = ys → ∃ ds, xs = ds ++ ys ∧ Chars ds ∧ EndDigits ds ∧
        Provider.fraction ds = some ds ∧ Provider.exponent ds = some [] :=
      fun e => ⟨[],e,by simp [Chars],rfl,rfl,rfl⟩
    split at h
    · cases h; exact ⟨.inr rfl,z rfl⟩
    unfold plain at h
    split at h
    · cases h
      exact ⟨by split <;> simp,z rfl⟩
    · contradiction

private theorem decimalValid (h : decimal neg nz n xs = some (k,ys)) :
    (k = 5 ∨ k = 6) ∧ ∃ ds, xs = ds ++ ys ∧ Chars ds ∧ EndDigits ds ∧
      (Provider.fraction ds).bind Provider.exponent = some [] := by
  unfold decimal at h
  split at h
  · rename_i start
    split at h
    · contradiction
    rename_i pos
    cases xs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.head?_cons,Option.some.injEq] at start
      subst b
      simp only [List.tail_cons] at h pos
      obtain ⟨kd,zs,r,ok,stop,_,done⟩ := powerValid h
      obtain ⟨c,ds,eq,_,good,full⟩ := prefixDigits pos
      refine ⟨kd,46 :: ((c :: ds) ++ zs),?_,(good.append ok).prepend (by decide),rfl,?_⟩
      · rw [eq,r]; simp only [List.cons_append,List.append_assoc]
      · change (Provider.digits ((c :: ds) ++ zs)).bind Provider.exponent = _
        rw [full zs stop]
        exact done
  · obtain ⟨kd,ds,r,ok,stop,f,e⟩ := powerValid h
    exact ⟨kd,ds,r,ok,stop,by rw [f]; exact e⟩

private theorem wholeValid (h : whole neg xs = some (k,ys)) :
    (k = 5 ∨ k = 6) ∧ ∃ b ds, xs = (b :: ds) ++ ys ∧ b ≠ 45 ∧ Chars (b :: ds) ∧
      ((Provider.integral (b :: ds)).bind Provider.fraction).bind Provider.exponent = some [] := by
  unfold whole at h
  split at h
  · rename_i zero
    cases xs with
    | nil => contradiction
    | cons c cs =>
      simp only [List.head?_cons,Option.some.injEq] at zero
      subst c
      obtain ⟨kd,ds,r,ok,_,done⟩ := decimalValid h
      change cs = _ at r
      exact ⟨kd,48,ds,by rw [r]; rfl,by decide,ok.prepend (by decide),done⟩
  · rename_i nz
    split at h
    · contradiction
    rename_i pos
    obtain ⟨kd,zs,r,ok,stop,done⟩ := decimalValid h
    obtain ⟨c,ds,eq,d,good,full⟩ := prefixDigits pos
    have nc : c ≠ 48 := by rw [eq] at nz; simpa using nz
    have nm : c ≠ 45 := by intro e; subst c; contradiction
    refine ⟨kd,c,ds ++ zs,?_,nm,good.append ok,?_⟩
    · rw [eq,r]; simp only [List.cons_append,List.append_assoc]
    · have parsed : Provider.integral (c :: (ds ++ zs)) = some zs := by
        simp [Provider.integral,nc]
        exact full zs stop
      rw [parsed]
      exact done

private theorem parseValid (h : parse xs = some (k,ys)) :
    (k = 5 ∨ k = 6) ∧ ∃ ds, xs = ds ++ ys ∧ 0 < ds.length ∧ Chars ds ∧
      Provider.number ds = true := by
  unfold parse at h
  split at h
  · rename_i minus
    cases xs with
    | nil => contradiction
    | cons c cs =>
      simp only [List.head?_cons,Option.some.injEq] at minus
      subst c
      obtain ⟨kd,b,ds,r,_,ok,done⟩ := wholeValid h
      change cs = _ at r
      refine ⟨kd,45 :: b :: ds,by rw [r]; rfl,by simp,ok.prepend (by decide),?_⟩
      simp [Provider.number,done]
  · obtain ⟨kd,b,ds,r,nm,ok,done⟩ := wholeValid h
    refine ⟨kd,b :: ds,r,by simp,ok,?_⟩
    simp [Provider.number,nm,done]

theorem sound (h : scan xs = some (k,n)) :
    (k = 5 ∨ k = 6) ∧ 0 < n ∧ n ≤ xs.length ∧ Provider.number (xs.take n) = true ∧
      ∀ b ∈ xs.take n, Provider.numberByte b = true := by
  unfold scan at h
  cases eq : parse xs with
  | none => rw [eq] at h; contradiction
  | some p =>
    obtain ⟨kind,ys⟩ := p
    rw [eq] at h
    cases h
    obtain ⟨kd,ds,r,pos,chars,valid⟩ := parseValid eq
    rw [r,List.length_append,Nat.add_sub_cancel,List.take_left]
    exact ⟨kd,pos,Nat.le_add_right _ _,valid,chars⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
