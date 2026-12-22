import Harness.Spec.Channel.HTTPS.Service

variable [deployment : Harness.Spec.Deployment]

/-! Each element of the block list is one `secure_read` result in http.c. The current block
and the unrequested suffix are kept separate because response tests in.at == in.end without
issuing a final read. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Http
open JobChannel.Harness (literal)

abbrev bodyMax : Nat := 4194304

structure Input where
  pending : Bytes
  blocks : List Bytes
  metadata : Nat

def take (s : Input) : Option (UInt8 × Input) :=
  match s.pending with
  | c :: cs => some (c, { s with pending := cs })
  | [] =>
    match s.blocks with
    | (c :: cs) :: rest =>
      if cs.length < 16384 then some (c, ⟨cs, rest, s.metadata⟩) else none
    | _ => none

def lineChar (c : UInt8) : Bool := c == 9 || (32 ≤ c && c ≤ 126)

/-- The last iteration, i = 8192, may supply the terminating CR. -/
def lineLoop : Nat → Input → Option (Bytes × Input)
  | 0, _ => none
  | fuel+1, s =>
    if s.metadata ≥ 65536 then none else
    match take { s with metadata := s.metadata+1 } with
    | none => none
    | some (c, t) =>
      if c = 13 then
        match take t with
        | some (10, u) => some ([], u)
        | _ => none
      else if lineChar c then
        (lineLoop fuel t).map fun (cs, u) => (c :: cs, u)
      else none

def getLine (s : Input) := lineLoop 8193 s

def data : Nat → Input → Option (Bytes × Input)
  | 0, s => some ([], s)
  | n+1, s =>
    match take s with
    | none => none
    | some (c, t) => (data n t).map fun (cs, u) => (c :: cs, u)

def lower (c : UInt8) : UInt8 :=
  if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

def equal (s word : Bytes) : Bool := s.map lower == word

def nameChar (c : UInt8) : Bool :=
  (97 ≤ lower c && lower c ≤ 122) || (48 ≤ c && c ≤ 57) ||
    (literal "!#$%&'*+-.^_`|~").contains c

def digitValue (b : UInt8) : Nat :=
  let c := (lower b).toNat
  if 48 ≤ c ∧ c ≤ 57 then c - 48 else
  if 97 ≤ c ∧ c ≤ 102 then c - 97 + 10 else 16

def sizeLoop (radix : Nat) : Nat → Bytes → Option Nat
  | n, [] => some n
  | n, c :: cs =>
    let d := digitValue c
    if d ≥ radix ∨ n > (bodyMax - d) / radix then none
    else sizeLoop radix (n * radix + d) cs

def sizeOfField (s : Bytes) (radix : Nat) : Option Nat :=
  if s = [] ∨ s.length > 10 then none else sizeLoop radix 0 s

def chunks : Nat → Nat → Input → Option (Bytes × Input)
  | 0, _, _ => none
  | fuel+1, used, s =>
    match getLine s with
    | none => none
    | some (line, t) =>
      match sizeOfField line 16 with
      | none => none
      | some n =>
        if n > bodyMax - used then none else
        if n = 0 then
          match getLine t with
          | some ([], u) => some ([], u)
          | _ => none
        else
          match data n t with
          | none => none
          | some (bs, u) =>
            match take u with
            | some (13, v) =>
              match take v with
              | some (10, w) =>
                (chunks fuel (used+n) w).map fun (cs, z) => (bs ++ cs, z)
              | _ => none
            | _ => none

def space (b : UInt8) : Bool := b == 32 || b == 9

def splitField (line : Bytes) : Option (Bytes × Bytes) :=
  let name := line.takeWhile (· != 58)
  match line.dropWhile (· != 58) with
  | [] => none
  | _ :: value =>
    if name.isEmpty || !name.all nameChar then none else
    some (name, ((value.dropWhile space).reverse.dropWhile space).reverse)

inductive Mode where
  | counted (n : Nat)
  | chunked

structure Fields where
  json : Bool
  framing : Option Mode
  identity : Bool

def jsonType (v : Bytes) : Bool :=
  equal v (literal "application/json") ||
  equal v (literal "application/json; charset=utf-8") ||
  equal v (literal "application/json;charset=utf-8")

def field (h : Fields) (name value : Bytes) : Option Fields :=
  if equal name (literal "content-type") then
    if h.json || !jsonType value then none else some { h with json := true }
  else if equal name (literal "content-length") then
    if h.framing.isSome then none else
    match sizeOfField value 10 with
    | some (n+1) => some { h with framing := some (.counted (n+1)) }
    | _ => none
  else if equal name (literal "transfer-encoding") then
    if h.framing.isSome || !equal value (literal "chunked") then none
    else some { h with framing := some .chunked }
  else if equal name (literal "content-encoding") then
    if h.identity || !equal value (literal "identity") then none
    else some { h with identity := true }
  else if equal name (literal "trailer") || equal name (literal "upgrade") ||
      equal name (literal "location") then none
  else some h

/-- The blank line counts toward the 128 iterations. -/
def headers : Nat → Fields → Input → Option (Mode × Input)
  | 0, _, _ => none
  | fuel+1, h, s =>
    match getLine s with
    | none => none
    | some (line, t) =>
      if line = [] then
        if h.json then h.framing.map fun m => (m, t) else none
      else
        match splitField line with
        | none => none
        | some (k, v) =>
          match field h k v with
          | none => none
          | some h' => headers fuel h' t

def readHead (s : Input) : Option (Mode × Input) :=
  match getLine s with
  | none => none
  | some (line, t) =>
    if line.take 13 = literal "HTTP/1.1 200 " then headers 128 ⟨false, none, false⟩ t
    else none

def entity : Mode → Input → Option (Bytes × Input)
  | .chunked, s => chunks 8192 0 s
  | .counted n, s => data n s

def response (blocks : List Bytes) : Bytes :=
  match readHead ⟨[], blocks, 0⟩ with
  | none => []
  | some (mode, s) =>
    match entity mode s with
    | some (bs, t) => if t.pending = [] then bs else []
    | none => []

def decimal (n : Nat) : Bytes :=
  if n < 10 then [(48+n).toUInt8] else decimal (n / 10) ++ [(48+n%10).toUInt8]
termination_by n
decreasing_by omega

def bearer : Bytes :=
  literal "POST /v1/responses HTTP/1.1\r\nHost: " ++ deployment.host ++
    literal "\r\nContent-Type: application/json\r\nAccept: application/json\r\nAccept-Encoding: identity\r\nConnection: close\r\nAuthorization: Bearer "

theorem bearer_clean : 0 ∉ bearer := by
  simp only [bearer, List.mem_append, not_or]
  exact ⟨⟨by decide, fun h => Harness.Spec.Deployment.hostNonzero h rfl⟩, by decide⟩

theorem bearer_length : bearer.length = 177 := by
  simp only [bearer, List.length_append, deployment.hostLength]
  decide

def suffix (n : Nat) := literal "\r\nContent-Length: " ++ decimal n ++ literal "\r\n\r\n"
def header (key : Bytes) (n : Nat) : Bytes := bearer ++ key ++ suffix n

structure Outcomes where
  started : Bool
  began : Bool
  sentHeader : Bool
  sentBody : Bool
  blocks : List Bytes

def lengths (key body : Nat) : Bool :=
  0 < key && key ≤ 1024 && 0 < body && body ≤ bodyMax

def attempts (key body : Bytes) (o : Outcomes) : List Bytes :=
  if lengths key.length body.length && o.started && o.began then
    header key body.length :: (if o.sentHeader then [body] else [])
  else []

def post (key body : Bytes) (o : Outcomes) : Bytes :=
  if lengths key.length body.length && o.started && o.began && o.sentHeader && o.sentBody
  then response o.blocks else []

omit deployment in
theorem decimal_length {k n : Nat} (pos : 0 < k) (small : n < 10^k) :
    (decimal n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [decimal]
    split
    · simp
    · rw [List.length_append, List.length_singleton, Nat.add_le_add_iff_right]
      rw [Nat.pow_succ] at small
      have hk : 0 < k := by
        cases k with
        | zero => simp at small; omega
        | succ _ => exact Nat.succ_pos _
      exact ih hk (by omega)

theorem header_space {key : Bytes} {n : Nat} (a : key.length ≤ 1024) (b : n ≤ bodyMax) :
    (header key n).length + 1 ≤ 1408 := by
  have hd := decimal_length (n := n) (k := 7) (by decide) (by unfold bodyMax at b; omega)
  have x : bearer.length = 177 := bearer_length
  have y : (literal "\r\nContent-Length: ").length = 18 := by decide
  have z : (literal "\r\n\r\n").length = 4 := by decide
  simp only [header, suffix, List.length_append, x, y, z]
  omega

omit deployment in
theorem size_bound {s : Bytes} {r n : Nat} (hr : 0 < r)
    (h : sizeOfField s r = some n) : n ≤ bodyMax := by
  suffices ∀ xs m, m ≤ bodyMax → sizeLoop r m xs = some n → n ≤ bodyMax by
    unfold sizeOfField at h
    split at h
    · contradiction
    · exact this s 0 (Nat.zero_le _) h
  intro xs
  induction xs with
  | nil =>
    intro m hm h
    rw [sizeLoop, Option.some.injEq] at h
    exact h ▸ hm
  | cons c cs ih =>
    intro m _ h
    rw [sizeLoop] at h
    split at h
    · contradiction
    · rename_i ok
      have bound : digitValue c ≤ bodyMax := by
        simp only [digitValue,bodyMax]
        split <;> (try split) <;> omega
      have room : m ≤ (bodyMax - digitValue c) / r := by omega
      have hm := (Nat.le_div_iff_mul_le hr).mp room
      exact ih _ (by omega) h

omit deployment in
theorem data_length {s t : Input} {n : Nat} {bs : Bytes}
    (h : data n s = some (bs,t)) : bs.length = n := by
  induction n generalizing s bs with
  | zero =>
    simp only [data, Option.some.injEq, Prod.mk.injEq] at h
    exact congrArg List.length h.1.symm
  | succ n ih =>
    rw [data] at h
    split at h
    · contradiction
    · obtain ⟨⟨xs,u⟩, read, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact congrArg Nat.succ (ih read)

omit deployment in
theorem chunks_bound {s t : Input} {i used : Nat} {bs : Bytes}
    (h : chunks i used s = some (bs,t)) : bs.length ≤ bodyMax - used := by
  induction i generalizing s used bs with
  | zero => contradiction
  | succ i ih =>
    rw [chunks] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h
    · split at h <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact Nat.zero_le _
    · split at h <;> try contradiction
      rename_i part
      have len := data_length part
      split at h <;> try contradiction
      split at h <;> try contradiction
      obtain ⟨⟨xs,u⟩, read, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      have room := ih read
      rw [List.length_append, len]
      omega

def Mode.ok : Mode → Prop
  | .counted n => 0 < n ∧ n ≤ bodyMax
  | .chunked => True

def Fields.ok (h : Fields) : Prop := ∀ m, h.framing = some m → m.ok

omit deployment in
theorem field_ok {h h' : Fields} {k v : Bytes} (valid : h.ok)
    (step : field h k v = some h') : h'.ok := by
  unfold field at step
  repeat' first | contradiction | (split at step) | (cases step; exact valid)
  all_goals
    cases step
    intro m hm
    cases hm
    first
    | exact True.intro
    | exact ⟨Nat.succ_pos _, size_bound (r := 10) (by decide) (by assumption)⟩

omit deployment in
theorem headers_ok {h : Fields} {s t : Input} {fuel : Nat} {m : Mode}
    (valid : h.ok) (step : headers fuel h s = some (m,t)) : m.ok := by
  induction fuel generalizing h s with
  | zero => contradiction
  | succ fuel ih =>
    rw [headers] at step
    split at step <;> try contradiction
    split at step
    · split at step <;> try contradiction
      obtain ⟨m', h', eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      exact valid _ h'
    · split at step <;> try contradiction
      split at step <;> try contradiction
      exact ih (field_ok valid (by assumption)) step

omit deployment in
theorem response_bound (blocks : List Bytes) : (response blocks).length ≤ bodyMax := by
  unfold response
  split <;> try exact Nat.zero_le _
  rename_i m s head
  have valid : m.ok := by
    unfold readHead at head
    split at head <;> try contradiction
    split at head <;> try contradiction
    exact headers_ok (by intro m hm; contradiction) head
  split <;> try exact Nat.zero_le _
  rename_i read
  split <;> try exact Nat.zero_le _
  cases m with
  | counted n => rw [data_length (n := n) read]; exact valid.2
  | chunked => exact chunks_bound (used := 0) (i := 8192) read

omit deployment in
theorem post_bound (key body : Bytes) (o : Outcomes) :
    (post key body o).length ≤ 4194304 := by
  rw [post]
  split
  · exact response_bound _
  · exact Nat.zero_le _

end JobChannel.HTTPS.Agent.ServiceElf.Http
