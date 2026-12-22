import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.Broker.Pop
import Harness.Proofs.Broker.PutBlock
import Harness.Proofs.Broker.Ret
import Harness.Proofs.ToolsArgsBytes
import Harness.Spec.Channel.Harness.Tools
import Harness.Spec.Controller.UtfDecode
import Harness.Proofs.Controller.UtfState

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ToolsArgs
local notation "Cursor" => ToolsTrace.Cursor
local notation "LocalPath" => ToolsTrace.LocalPath
local notation "Pushed" => ToolsTrace.Pushed
local notation "PutBlock" => ToolsTrace.PutBlock
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools

def readerSpace (b : UInt8) : Bool := spaceTable[b.toNat]? == some 1

theorem readerSpace_eq : readerSpace = whitespace := by
  funext b
  exact (show ∀ x, readerSpace x = whitespace x by decide) b

def space (raw : Bytes) := raw.dropWhile readerSpace

theorem space_eq (raw : Bytes) : space raw = ws raw := by rw [space, readerSpace_eq, ws]

theorem space_length (raw : Bytes) : (space raw).length ≤ raw.length :=
  (List.dropWhile_sublist readerSpace).length_le

def digitValue (b : UInt8) : Option Nat :=
  if b - 48 ≤ 9 then some (b.toNat - 48)
  else if b - 97 ≤ 5 then some (b.toNat - 87)
  else if b - 65 ≤ 5 then some (b.toNat - 55)
  else none

theorem digitValue_eq : digitValue = hexValue := by
  funext b
  exact (show ∀ x, digitValue x = hexValue x by decide) b

structure HexResult where
  rest : Bytes
  written : Option Nat
  deriving DecidableEq

def HexResult.result (r : HexResult) := r.written.map fun v => (v,r.rest)

def hexLoop : Nat → Bytes → Nat → HexResult
  | 0, xs, v => ⟨xs,some v⟩
  | _+1, [], _ => ⟨[],none⟩
  | n+1, b :: xs, v =>
    match digitValue b with
    | none => ⟨xs,none⟩
    | some d => hexLoop n xs (16*v+d)

def hex4 (xs : Bytes) : HexResult :=
  if xs.length < 4 then ⟨xs,none⟩ else hexLoop 4 xs 0

theorem hex4_short {xs : Bytes} (short : xs.length < 4) :
    hex4 xs = ⟨xs,none⟩ := by rw [hex4, ite_eq_left short]

theorem hex4_bad_digit (xs : Bytes) :
    hex4 (48 :: 49 :: 103 :: 50 :: xs) = ⟨50 :: xs,none⟩ := by
  rw [hex4, ite_eq_right (by simp)]
  rfl

theorem hex4_eq (xs : Bytes) : (hex4 xs).result = codeUnit xs := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a :: b :: c :: d :: tail =>
    rw [hex4, ite_eq_right (by simp),codeUnit]
    simp only [hexLoop,digitValue_eq,bind,pure]
    cases hexValue a with
    | none => rfl
    | some x =>
      cases hexValue b with
      | none => rfl
      | some y =>
        cases hexValue c with
        | none => rfl
        | some z =>
          cases hexValue d with
          | none => rfl
          | some w =>
            change some (16*(16*(16*(16*0+x)+y)+z)+w,tail) = some (4096*x + 256*y + 16*z + w,tail)
            simp only [Option.some.injEq,Prod.mk.injEq,and_true]
            omega

private theorem hexValue_lt {b : UInt8} {v : Nat} (h : hexValue b = some v) : v < 16 := by
  unfold hexValue at h
  dsimp only at h
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  contradiction

theorem hex4_spec {s tail : Bytes} {v : Nat} (ok : (hex4 s).result = some (v,tail)) :
    s.length = 4 + tail.length ∧ v ≤ 0xffff ∧
    ∃ a b c d x y z w, s = a :: b :: c :: d :: tail ∧
      hexValue a = some x ∧ hexValue b = some y ∧ hexValue c = some z ∧
      hexValue d = some w ∧ v = 4096*x + 256*y + 16*z + w := by
  rw [hex4_eq] at ok
  match s with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a :: b :: c :: d :: rest =>
    rw [codeUnit] at ok
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    change some (4096*x + 256*y + 16*z + w,rest) = some (v,tail) at h
    cases h
    refine ⟨by simp only [List.length_cons]; omega,?_,a,b,c,d,x,y,z,w,rfl,hx,hy,hz,hw,rfl⟩
    have := hexValue_lt hx
    have := hexValue_lt hy
    have := hexValue_lt hz
    have := hexValue_lt hw
    omega

def scalar (raw : Bytes) : Option (Nat × Bytes) := do
  let (x,tail) ← (hex4 raw).result
  if x = 0 ∨ (0xdc00 ≤ x ∧ x ≤ 0xdfff) then none
  else if 0xd800 ≤ x ∧ x ≤ 0xdbff then
    let 92 :: 117 :: rest := tail | none
    let (y,rest) ← (hex4 rest).result
    if 0xdc00 ≤ y ∧ y ≤ 0xdfff then
      return (0x10000 + (x-0xd800)*1024 + (y-0xdc00),rest)
    else none
  else return (x,tail)

theorem scalar_spec {s tail : Bytes} {v : Nat} (h : scalar s = some (v,tail)) :
    0 < v ∧ v.isValidChar ∧
    ((v ≤ 0xffff ∧ s.length = 4 + tail.length) ∨
     (0x10000 ≤ v ∧ s.length = 10 + tail.length)) := by
  unfold scalar at h
  obtain ⟨⟨x,rest⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨len,limit,_⟩ := hex4_spec hx
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h
    · obtain ⟨⟨y,left⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
      have low := (hex4_spec hy).1
      dsimp only at h
      split at h
      · change some (0x10000 + (x-0xd800)*1024 + (y-0xdc00),left) = some (v,tail) at h
        obtain ⟨eq,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [List.length_cons] at len
        unfold Nat.isValidChar
        omega
      · contradiction
    · contradiction
  · cases h
    unfold Nat.isValidChar
    omega

def encodeScalar (v : Nat) : Bytes :=
  if v ≤ 127 then [UInt8.ofNat v]
  else if v ≤ 2047 then [UInt8.ofNat (v/64 + 192), UInt8.ofNat (v%64 + 128)]
  else if v ≤ 65535 then
    [UInt8.ofNat (v/4096 + 224), UInt8.ofNat (v/64%64 + 128), UInt8.ofNat (v%64 + 128)]
  else [UInt8.ofNat (v/262144 + 240), UInt8.ofNat (v/4096%64 + 128),
    UInt8.ofNat (v/64%64 + 128), UInt8.ofNat (v%64 + 128)]

theorem encodeScalar_eq {v : Nat} (ok : v.isValidChar) :
    encodeScalar v = literal (String.singleton (Char.ofNat v)) := by
  have val : (Char.ofNat v).val.toNat = v := by
    rw [Char.ofNat, dite_eq_left ok]
    rfl
  rw [literal,String.toUTF8_eq_toByteArray,String.toByteArray_singleton,
      List.utf8Encode_singleton,List.data_toByteArray,List.toList_toArray]
  simp only [encodeScalar,String.utf8EncodeChar,val]
  unfold Nat.isValidChar at ok
  split
  · rfl
  split
  · rw [Nat.mod_eq_of_lt (show v/64 < 32 by omega)]
  split
  · rw [Nat.mod_eq_of_lt (show v/4096 < 16 by omega)]
  · rw [Nat.mod_eq_of_lt (show v/262144 < 8 by omega)]

theorem encodeScalar_safe {v : Nat} (pos : 0 < v) (ok : v.isValidChar) :
    0 ∉ encodeScalar v ∧ (encodeScalar v).length ≤ 4 := by
  have nonzero (n : Nat) (low : 0 < n) (high : n < 256) : (0 : UInt8) ≠ UInt8.ofNat n := by
    intro eq
    have e := congrArg UInt8.toNat eq
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt high] at e
    exact Nat.ne_of_gt low e.symm
  unfold Nat.isValidChar at ok
  unfold encodeScalar
  split
  · exact ⟨by simpa only [List.mem_singleton] using nonzero v pos (by omega),by simp⟩
  split
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨nonzero _ (by omega) (by omega),nonzero _ (by omega) (by omega)⟩,by simp⟩
  split
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨⟨?_,?_,?_⟩,by simp⟩ <;> apply nonzero <;> omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨⟨?_,?_,?_,?_⟩,by simp⟩ <;> apply nonzero <;> omega

def uEscape (raw : Bytes) := (scalar raw).map fun p => (encodeScalar p.1,p.2)

theorem uEscape_eq (s : Bytes) : uEscape s = unicode s := by
  have eq : uEscape s = (scalar s).map (fun p => (literal (String.singleton (Char.ofNat p.1)),p.2)) := by
    unfold uEscape
    cases h : scalar s with
    | none => rfl
    | some p =>
      rcases p with ⟨v,tail⟩
      simp only [Option.map_some,encodeScalar_eq (scalar_spec h).2.1]
  rw [eq,scalar,unicode]
  simp only [hex4_eq,bind]
  cases codeUnit s with
  | none => rfl
  | some p =>
    rcases p with ⟨x,tail⟩
    simp only [Option.bind_some]
    split
    · rfl
    split
    · split
      · rename_i rest
        change _ = (codeUnit rest).bind (fun p =>
          if 0xdc00 ≤ p.1 ∧ p.1 ≤ 0xdfff then
            some (literal (String.singleton (Char.ofNat (0x10000 + (x-0xd800)*1024 + (p.1-0xdc00)))), p.2)
          else none)
        cases codeUnit rest with
        | none => rfl
        | some p =>
          rcases p with ⟨y,left⟩
          simp only [Option.bind_some]
          split <;> rfl
      · rename_i no
        split
        · exact (no _ rfl).elim
        · rfl
    · rfl

def escape : Bytes → Option (Bytes × Bytes)
  | 34 :: xs => some ([34],xs)
  | 47 :: xs => some ([47],xs)
  | 92 :: xs => some ([92],xs)
  | 98 :: xs => some ([8],xs)
  | 102 :: xs => some ([12],xs)
  | 110 :: xs => some ([10],xs)
  | 114 :: xs => some ([13],xs)
  | 116 :: xs => some ([9],xs)
  | 117 :: xs => uEscape xs
  | _ => none

theorem escape_eq (xs : Bytes) : escape xs = escaped xs := by
  unfold escape escaped
  simp only [uEscape_eq]
  rfl

theorem escape_safe {xs b rest : Bytes} (ok : escape xs = some (b,rest)) :
    0 ∉ b ∧ b.length + rest.length ≤ xs.length := by
  unfold escape at ok
  split at ok
  all_goals first | contradiction | (cases ok; exact ⟨by decide,by simp [Nat.add_comm]⟩) | skip
  unfold uEscape at ok
  obtain ⟨⟨v,tail⟩,h,hout⟩ := Option.map_eq_some_iff.mp ok
  cases hout
  obtain ⟨pos,valid,len⟩ := scalar_spec h
  obtain ⟨nz,bound⟩ := encodeScalar_safe pos valid
  exact ⟨nz,by simp only [List.length_cons]; omega⟩

theorem hex4_suffix (xs : Bytes) :
    (hex4 xs).rest.length ≤ xs.length ∧ xs.drop (xs.length - (hex4 xs).rest.length) = (hex4 xs).rest := by
  suffices loop : ∀ n ys v, (hexLoop n ys v).rest.length ≤ ys.length ∧
      ys.drop (ys.length - (hexLoop n ys v).rest.length) = (hexLoop n ys v).rest by
    rw [hex4]
    split
    · simp
    · exact loop _ _ _
  intro n
  induction n with
  | zero => intro ys v; simp [hexLoop]
  | succ n ih =>
    intro ys v
    cases ys with
    | nil => simp [hexLoop]
    | cons b tail =>
      rw [hexLoop]
      cases e : digitValue b with
      | none => simp
      | some d =>
        obtain ⟨le,eq⟩ := ih tail (16*v+d)
        dsimp only
        rw [List.length_cons,show tail.length+1-(hexLoop n tail (16*v+d)).rest.length =
            tail.length-(hexLoop n tail (16*v+d)).rest.length+1 by omega,List.drop_succ_cons]
        exact ⟨by omega,eq⟩

def unicodeRest (xs : Bytes) : Bytes :=
  let r := hex4 xs
  match r.written with
  | none => r.rest
  | some x =>
    if 0xd800 ≤ x ∧ x ≤ 0xdbff then
      match r.rest with
      | 92 :: 117 :: tail => (hex4 tail).rest
      | 92 :: tail => tail
      | tail => tail
    else r.rest

def failedEscapeRest : Bytes → Bytes
  | [] => []
  | b :: rest => if b = 117 then unicodeRest rest else rest

private theorem failedEscape_bound (xs : Bytes) : (failedEscapeRest xs).length ≤ xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons b xs =>
    rw [failedEscapeRest,List.length_cons]
    split
    · have le := (hex4_suffix xs).1
      simp only [unicodeRest]
      split
      · omega
      split
      · split
        · rename_i tail eq
          rw [eq,List.length_cons,List.length_cons] at le
          have := (hex4_suffix tail).1
          omega
        · rename_i tail eq
          rw [eq,List.length_cons] at le
          omega
        · omega
      · omega
    · omega

structure StringRun where
  success : Bool
  payload : Bytes
  rest : Bytes

def StringRun.stores (r : StringRun) := if r.success then r.payload ++ [0] else r.payload
def StringRun.result (r : StringRun) := if r.success then some (r.payload,r.rest) else none

def stringLoop : Nat → Bytes → Bytes → StringRun
  | 0, xs, out => ⟨false,out,xs⟩
  | _+1, [], out => ⟨false,out,[]⟩
  | _+1, 34 :: xs, out => ⟨true,out,space xs⟩
  | n+1, 92 :: xs, out =>
    match escape xs with
    | none => ⟨false,out,failedEscapeRest xs⟩
    | some (b,tail) => stringLoop n tail (out ++ b)
  | n+1, b :: xs, out =>
    if b < 32 then ⟨false,out,xs⟩ else stringLoop n xs (out ++ [b])

def string (raw : Bytes) : StringRun :=
  match space raw with
  | 34 :: tail => stringLoop tail.length tail []
  | other => ⟨false,[],other⟩

theorem stringLoop_eq (fuel : Nat) (raw acc : Bytes) :
    (stringLoop fuel raw acc.reverse).result = quotedTail fuel raw acc := by
  induction fuel generalizing raw acc with
  | zero => rfl
  | succ n ih =>
    match raw with
    | [] => rfl
    | b :: xs =>
      by_cases q : b = 34
      · subst b; simp [stringLoop,StringRun.result,space_eq,quotedTail]
      by_cases e : b = 92
      · subst b
        simp only [stringLoop,quotedTail,← escape_eq]
        cases escape xs with
        | none => rfl
        | some p =>
          rcases p with ⟨chunk,tail⟩
          simpa only [List.reverse_append,List.reverse_reverse] using ih tail (chunk.reverse ++ acc)
      simp only [stringLoop,quotedTail]
      split
      · rfl
      · simpa only [List.reverse_cons] using ih xs (b :: acc)

theorem string_eq (raw : Bytes) : (string raw).result = quotedField raw := by
  rw [string,space_eq,quotedField]
  generalize ws raw = xs
  split
  · exact stringLoop_eq _ _ []
  · rename_i no
    split
    · exact (no _ rfl).elim
    · rfl

theorem stringLoop_safe (fuel : Nat) (xs out : Bytes) (clean : 0 ∉ out) :
    0 ∉ (stringLoop fuel xs out).payload ∧
    (stringLoop fuel xs out).stores.length + (stringLoop fuel xs out).rest.length ≤
      out.length + xs.length := by
  induction fuel generalizing xs out with
  | zero => exact ⟨clean,Nat.le_refl _⟩
  | succ n ih =>
    match xs with
    | [] => exact ⟨clean,Nat.le_refl _⟩
    | b :: tail =>
      by_cases q : b = 34
      · subst b
        refine ⟨clean,?_⟩
        simp only [stringLoop,StringRun.stores,ite_true,List.length_append,List.length_cons,List.length_nil]
        have := space_length tail
        omega
      by_cases e : b = 92
      · subst b
        simp only [stringLoop]
        cases h : escape tail with
        | none =>
          refine ⟨clean,?_⟩
          exact Nat.add_le_add_left (Nat.le_succ_of_le (failedEscape_bound tail)) _
        | some p =>
          rcases p with ⟨chunk,rest⟩
          obtain ⟨nz,le⟩ := escape_safe h
          obtain ⟨valid,bound⟩ := ih rest (out ++ chunk) (by simp [clean,nz])
          rw [List.length_append] at bound
          exact ⟨valid,by simp only [List.length_cons]; omega⟩
      simp only [stringLoop]
      split
      · exact ⟨clean,Nat.add_le_add_left (Nat.le_succ _) _⟩
      · rename_i large
        have nz : (0 : UInt8) ≠ b := by intro e; subst b; exact large (by decide)
        obtain ⟨valid,bound⟩ := ih tail (out ++ [b]) (by simp [clean,nz])
        simp only [List.length_append,List.length_cons,List.length_nil] at bound
        exact ⟨valid,by simp only [List.length_cons]; omega⟩

theorem string_safe (raw : Bytes) :
    0 ∉ (string raw).payload ∧
    (string raw).stores.length + (string raw).rest.length ≤ raw.length := by
  have len := space_length raw
  rw [string]
  split
  · rename_i tail eq
    rw [eq,List.length_cons] at len
    obtain ⟨clean,bound⟩ := stringLoop_safe tail.length tail [] (by simp)
    rw [List.length_nil] at bound
    exact ⟨clean,by omega⟩
  · simpa [StringRun.stores] using len

theorem string_success {raw v tail : Bytes} (ok : (string raw).result = some (v,tail)) :
    (string raw).stores = v ++ [0] ∧ 0 ∉ v ∧ v.length + 1 + tail.length ≤ raw.length := by
  have h := string_safe raw
  unfold StringRun.result at ok
  split at ok
  · rename_i yes
    cases ok
    simp only [StringRun.stores,yes,ite_true,List.length_append,List.length_cons,
      List.length_nil] at h ⊢
    exact ⟨trivial,h⟩
  · contradiction

def pathStep (stack : Place) (s : String) : Option Place :=
  if s.isEmpty || s == "." then some stack
  else if s = ".." then
    match stack with
    | .work (_ :: ps) => some (.work ps)
    | _ => none
  else match stack with
    | .absolute => if s = "work" then some (.work []) else none
    | .work ps => if partOK (literal s) then some (.work (literal s :: ps)) else none

theorem pathStep_eq : pathStep = component := by
  funext stack s
  by_cases parent : s = ".."
  · subst s
    cases stack with
    | absolute => rfl
    | work ps => cases ps <;> rfl
  · cases stack <;> simp [pathStep,component,parent]

def wellFormed : Place → Prop
  | .absolute => True
  | .work ps => ps.all partOK = true

theorem pathStep_preserves {stack next : Place} {s : String} (valid : wellFormed stack)
    (ok : pathStep stack s = some next) : wellFormed next := by
  rw [pathStep_eq,component.eq_def] at ok
  split at ok
  · cases ok; exact valid
  cases stack with
  | absolute =>
    dsimp only at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | work ps =>
    dsimp only at ok
    split at ok
    · cases ps with
      | nil => contradiction
      | cons x xs =>
        cases ok
        exact (Bool.and_eq_true _ _ |>.mp valid).2
    · split at ok
      · rename_i part
        cases ok
        exact Bool.and_eq_true _ _ |>.mpr ⟨part,valid⟩
      · contradiction

theorem fold_preserves {stack next : Place} {parts : List String}
    (valid : wellFormed stack) (ok : parts.foldlM pathStep stack = some next) :
    wellFormed next := by
  induction parts generalizing stack with
  | nil => cases ok; exact valid
  | cons p tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (pathStep_preserves valid hq) h

def normalize (input : Bytes) : Option Path := do
  if input.isEmpty || input.length > 255 || input.contains 0 then none else
  let s ← String.fromUTF8? ⟨input.toArray⟩
  let start := if s.startsWith "/" then Place.absolute else .work []
  let .work ps ← (s.splitOn "/").foldlM pathStep start | none
  return ⟨ps.reverse⟩

theorem normalize_eq : normalize = simplify := by
  funext input
  rw [normalize,pathStep_eq,simplify]
  rfl

theorem normalize_parts {input : Bytes} {p : Path} (ok : normalize input = some p) :
    p.parts.all partOK = true := by
  unfold normalize at ok
  split at ok
  · contradiction
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨stack,hs,h⟩ := Option.bind_eq_some_iff.mp h
  have init : wellFormed (if s.startsWith "/" then Place.absolute else .work []) := by
    split <;> simp [wellFormed]
  have valid := fold_preserves init hs
  cases stack with
  | absolute => contradiction
  | work ps =>
    cases h
    simp only [List.all_reverse]
    exact valid

def path (allowRoot : Bool) (input : Bytes) : Option Path := do
  let p ← normalize input
  if p.bytes.length ≥ 256 || (p.bytes.length == 5 && !allowRoot) then none
  else some p

theorem root_iff (p : Path) : p.bytes.length = 5 ↔ p.parts = [] := by
  rcases p with ⟨ps⟩
  cases ps with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs =>
    simp [Path.bytes,show (literal "/work").length = 5 by rfl]

theorem path_eq (t : Tool) (input : Bytes) :
    path (t == .listDir) input = resolve t input := by
  rw [path,resolve,← normalize_eq]
  cases h : normalize input with
  | none => rfl
  | some p =>
    have parts := normalize_parts h
    simp only [Option.bind_some,UnderWork,parts, and_true]
    by_cases root : p.parts = []
    · have len := (root_iff p).mpr root
      by_cases tag : t = .listDir <;> simp [len,root,tag]
    · have len := mt (root_iff p).mp root
      by_cases small : p.bytes.length ≤ 255
      · simp [root,len,small,show ¬p.bytes.length ≥ 256 by omega]
      · simp [small,show p.bytes.length ≥ 256 by omega]

structure Canonical (allowRoot : Bool) (dest : Bytes) : Prop where
  layout : ∃ p : Path, dest = p.bytes ++ [0] ∧ p.bytes.length < 256 ∧ 0 ∉ p.bytes ∧
    (allowRoot = false → 5 < p.bytes.length ∧ p.bytes[5]? = some 47) ∧
    ∀ x ∈ p.parts, 1 ≤ x.length ∧ x.length ≤ 60 ∧ x ≠ literal "." ∧ x ≠ literal ".." ∧
      47 ∉ x ∧ 0 ∉ x ∧ text x = true
  base : literal "/work" <+: dest
  away : dest ≠ literal "/" ++ [0] ∧ dest ≠ literal "/secret" ++ [0]

theorem canonical_buffer {t : Tool} {p : Path} (ok : UnderWork t p) :
    Canonical (t == .listDir) (p.bytes ++ [0]) := by
  obtain ⟨pre,len,root,parts⟩ := canonical ok
  have nz (x : Bytes) (mem : x ∈ p.parts) : 0 ∉ x := by
    have h := (parts x mem).2.2.1
    simp [text] at h
    exact h.1
  have clean : (0 : UInt8) ∉ p.bytes := by
    rw [Path.bytes,List.mem_append]
    intro h
    rcases h with base | tail
    · exact (show (0 : UInt8) ∉ literal "/work" by decide) base
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp tail
    exact (List.mem_cons.mp h).elim (by decide) (nz x hx)
  have work := List.prefix_append_of_prefix (l₃ := [0]) pre
  refine ⟨⟨p,rfl,by omega,clean,?_,?_⟩,work,?_⟩
  · intro strict
    have ne : p.parts ≠ [] := by
      intro empty
      rw [root empty] at strict
      contradiction
    rw [Path.bytes]
    cases eq : p.parts with
    | nil => contradiction
    | cons x ps =>
      rw [List.flatMap_cons,List.cons_append]
      exact ⟨by rw [List.length_append,List.length_cons,show (literal "/work").length = 5 by rfl]
                omega,rfl⟩
  · intro x hx
    obtain ⟨a,b,c,d,e,f⟩ := parts x hx
    exact ⟨a,b,e,f,d,nz x hx,c⟩
  · have front := List.prefix_iff_eq_take.mp work
    constructor
    · intro h
      rw [h] at front
      exact (by decide : literal "/work" ≠ (literal "/" ++ [0]).take (literal "/work").length) front
    · intro h
      rw [h] at front
      exact (by decide : literal "/work" ≠ (literal "/secret" ++ [0]).take (literal "/work").length) front

theorem path_work_confined {allowRoot : Bool} {input : Bytes} {p : Path}
    (ok : path allowRoot input = some p) : Canonical allowRoot (p.bytes ++ [0]) := by
  cases allowRoot with
  | false =>
    have h : resolve .readFile input = some p := by rw [← path_eq]; exact ok
    exact canonical_buffer (resolved h).2
  | true =>
    have h : resolve .listDir input = some p := by rw [← path_eq]; exact ok
    exact canonical_buffer (resolved h).2

section
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] [StackModel σ]
  {s : X86.State σ}

theorem hex4_short_ret_traced (h : Binary.Site hex4Code s 0xe30)
    (first : DataReadable s (gpr s 7) 8)
    (last : DataReadable s (gpr s 7 + 8) 8)
    (short : (memLoad s.external (gpr s 7 + 8) 64 - memLoad s.external (gpr s 7) 64).toNat < 4)
    (retSlot : DataReadable s (stackPtr s) 8) (target : (stackTop s).toNat < memoryLimit σ) :
    ∃ t, ToolsTrace.Returning t.RIP (Binary.LocalPath hex4Code s t) (LocalPath hex4Code s t) ∧ Binary.Returned s t ∧ t.external = s.external ∧ dword t 0 = 0 := by
  obtain ⟨a,ha,ea⟩ := ToolsTrace.exec h.tracked 0xe34
    (mov_r64_m64_effect_step_data 0x100000e30 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000e30 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,last⟩ rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 8) 64) := by
    refine written (t := a) (s := s) (d := 1) ea.writes ?_
    intro j ne
    exact ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  have rd : DataReadable a (gpr a 7 + 0) 8 := by
    rw [ga]
    change DataReadable a (gpr s 7 + 0#64) 8
    rw [BitVec.add_zero]
    exact first.of_external_eq ha.mem
  obtain ⟨b,hb,eb⟩ := ToolsTrace.exec ha 0xe37
    (sub_r64_m64_effect_step_data 0x100000e34 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (sub_r64_m64_effect_exact_data 0x100000e34 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨ha.rip,rd⟩ rfl rfl rfl rfl
  have gb : gpr b = setReg (gpr a) 1 (gpr a 1 - memLoad a.external (gpr a 7 + 0) 64) := by
    refine written (t := b) (s := a) (d := 1) eb.writes ?_
    intro j ne
    exact eb.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨c,hc,ec⟩ := ToolsTrace.exec hb 0xe39
    (xor_r32_r32_effect_step 0x100000e37 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000e37 0xc0 (by decide))
    hb.rip rfl rfl rfl rfl
  have gc : gpr c = setReg (gpr b) 0 ((dword b 0 ^^^ dword b 0).setWidth 64) := by
    refine written (t := c) (s := b) (d := 0) ec.writes ?_
    intro j ne
    exact ec.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  rw [BitVec.xor_self] at gc
  have less : (gpr c 1).toNat < 4 := by
    rw [gc,gb,ga,ha.mem]
    change (memLoad s.external (gpr s 7 + 8) 64 - memLoad s.external (gpr s 7 + 0#64) 64).toNat < 4
    rw [BitVec.add_zero]
    exact short
  obtain ⟨d,hd,ed⟩ := ToolsTrace.exec hc 0xe3d
    (cmp_r64_imm8_effect_step 0x100000e39 0x48 0xf9 4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000e39 0x48 0xf9 4 (by decide) (by decide) (by decide))
    hc.rip rfl rfl rfl rfl
  have gd : gpr d = gpr c :=
    funext fun j => ed.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have flag : cond d 12 = true := by
    have f : CoreTransfer.status d = cmpSpec (gpr c 1) 4 := sameFlags ed.flags
    rw [CoreTransfer.cond,f]
    have small : gpr c 1 = 0 ∨ gpr c 1 = 1 ∨ gpr c 1 = 2 ∨ gpr c 1 = 3 := by
      have casesN : (gpr c 1).toNat = 0 ∨ (gpr c 1).toNat = 1 ∨
          (gpr c 1).toNat = 2 ∨ (gpr c 1).toNat = 3 := by omega
      rcases casesN with e | e | e | e
      · exact .inl (BitVec.eq_of_toNat_eq e)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq e))
      · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq e)))
      · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq e)))
    rcases small with e | e | e | e <;> rw [e] <;> decide
  obtain ⟨u,hu,eu⟩ := ToolsTrace.exec hd 0xee8
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e3d)
      (jcc_rel32_effect_step 0x100000e3d 12 0xa5)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e3d)
      (jcc_rel32_effect_exact 0x100000e3d 12 0xa5)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    hd.rip rfl rfl rfl
    (by change (if cond d 12 then pcAt 0xee8 else pcAt 0xe43) = _
        rw [flag]; rfl)
  have gu : gpr u = gpr d :=
    funext fun j => eu.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have sp : stackPtr u = stackPtr s := by
    change gpr u 4 = gpr s 4
    rw [gu,gd,gc,gb,ga]
    rfl
  have saved : ∀ j ∈ preserved, gpr u j = gpr s j := by
    intro j hj
    have clean : j ≠ 0 ∧ j ≠ 1 := (show ∀ r ∈ preserved, r ≠ 0 ∧ r ≠ 1 by decide) j hj
    rw [gu,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right clean.1,ite_eq_right clean.2]
  obtain ⟨t,run,ret,mem,value⟩ := ToolsTrace.leaf hu sp saved retSlot target rfl rfl
  rw [dword,dword,gu,gd,gc] at value
  exact ⟨t,run,ret,mem,value⟩

theorem hex4_short_ret (h : Binary.Site hex4Code s 0xe30)
    (first : DataReadable s (gpr s 7) 8)
    (last : DataReadable s (gpr s 7 + 8) 8)
    (short : (memLoad s.external (gpr s 7 + 8) 64 - memLoad s.external (gpr s 7) 64).toNat < 4)
    (retSlot : DataReadable s (stackPtr s) 8) (target : (stackTop s).toNat < memoryLimit σ) :
    ∃ t, Binary.LocalPath hex4Code s t ∧ Binary.Returned s t ∧ t.external = s.external ∧ dword t 0 = 0 := by
  obtain ⟨u,p,r,m,v⟩ := hex4_short_ret_traced h first last short retSlot target
  exact ⟨u,p.forget,r,m,v⟩

end
  
section HexMachine
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem xe44 (h : Cursor hex4Code origin s 0xe44) :
    ∃ t, Cursor hex4Code origin t 0xe47 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe47
    (mov_r64_r64_effect_step 0x100000e44 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000e44 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xe47 [DataModel σ] (h : Cursor hex4Code origin s 0xe47) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, Cursor hex4Code origin t 0xe4a ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe4a
    (mov_r64_m64_effect_step_data 0x100000e47 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000e47 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xe4a (h : Cursor hex4Code origin s 0xe4a) :
    ∃ t, Cursor hex4Code origin t 0xe4d ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe4d
    (inc_r64_effect_step 0x100000e4a 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000e4a 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xe4d (h : Cursor hex4Code origin s 0xe4d) :
    ∃ t, Cursor hex4Code origin t 0xe4f ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe4f
    (xor_r32_r32_effect_step 0x100000e4d 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000e4d 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xe4f (h : Cursor hex4Code origin s 0xe4f) :
    ∃ t, Cursor hex4Code origin t 0xe52 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe52
    (xor_r32_r32_rex_effect_step 0x100000e4f 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000e4f 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem xe52 (h : Cursor hex4Code origin s 0xe52) :
    ∃ t, Cursor hex4Code origin t 0xe54 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe54
    (xor_r32_r32_effect_step 0x100000e52 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000e52 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xe54 (h : Cursor hex4Code origin s 0xe54) :
    ∃ t, Cursor hex4Code origin t 0xe60 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe60
    (nop_m_effect_step 0x100000e54 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000e54 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xe60 [DataModel σ] (h : Binary.Site hex4Code s 0xe60)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xe63 (gpr s 7 + 0) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0xe63 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x100000e60 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000e60 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xee0 [DataModel σ] (h : Binary.Site hex4Code s 0xee0)
    (w : DataWritable s (gpr s 6 + 0) 4) :
    ∃ t, PutBlock s t 0xee2 (gpr s 6 + 0) (dword s 1) := by
  refine ToolsTrace.putBlock (n := 32) h 0xee2 w (dword s 1)
    (mov_m32_r32_low_effect_step_data 0x100000ee0 1 (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000ee0 1 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

private theorem xe63 [DataModel σ] (h : Cursor hex4Code origin s 0xe63) (rd : DataReadable s (gpr s 0 + (-1#64)) 1) :
    ∃ t, Cursor hex4Code origin t 0xe68 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (gpr s 0 + (-1#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe68
    (movzx_r32_m8_rex_effect_step_data 0x100000e63 0x44 (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000e63 0x44 (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem xe68 (h : Cursor hex4Code origin s 0xe68) :
    ∃ t, Cursor hex4Code origin t 0xe6b ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 <<< 4).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe6b
    (shl_r32_imm8_effect_step 0x100000e68 0xe1 0x4 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x100000e68 0xe1 0x4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xe6b (h : Cursor hex4Code origin s 0xe6b) :
    ∃ t, Cursor hex4Code origin t 0xe6f ∧
      gpr t = setReg (gpr s) 10 (((gpr s 9 + (-48#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe6f
    (lea_r32_rex_effect_step 0x100000e6b 0x45 (by decide) 2 (.base 9 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000e6b 0x45 (by decide) 2 (.base 9 (.d8 0xd0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xe6f (h : Cursor hex4Code origin s 0xe6f) :
    ∃ t, Cursor hex4Code origin t 0xe73 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 10).toNat ≤ 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe73
    (cmp_r8_imm8_rex_effect_step 0x100000e6f 0x41 0xfa 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000e6f 0x41 0xfa 0x9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 10) 9 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xe73 [DataModel σ] (h : Cursor hex4Code origin s 0xe73) :
    ∃ t, Cursor hex4Code origin t (if cond s 7 then 0xe80 else 0xe75) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xe80 else 0xe75)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e73) (jcc_rel8_effect_step 0x100000e73 7 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e73) (jcc_rel8_effect_exact 0x100000e73 7 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xe80 else pcAt 0xe75) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xe75 (h : Cursor hex4Code origin s 0xe75) :
    ∃ t, Cursor hex4Code origin t 0xe78 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe78
    (add_r32_r32_rex_effect_step 0x100000e75 0x44 0xc9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000e75 0x44 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xe78 (h : Cursor hex4Code origin s 0xe78) :
    ∃ t, Cursor hex4Code origin t 0xe7b ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + (-48#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe7b
    (add_r32_imm8_effect_step 0x100000e78 0xc1 0xd0 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000e78 0xc1 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xe7b [DataModel σ] [StackModel σ] (h : Cursor hex4Code origin s 0xe7b) :
    ∃ t, Cursor hex4Code origin t 0xeb0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xeb0
    (jmp_rel8_effect_step_data 0x100000e7b 0x33 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000e7b 0x33 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xe80 (h : Cursor hex4Code origin s 0xe80) :
    ∃ t, Cursor hex4Code origin t 0xe84 ∧
      gpr t = setReg (gpr s) 10 (((gpr s 9 + (-97#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe84
    (lea_r32_rex_effect_step 0x100000e80 0x45 (by decide) 2 (.base 9 (.d8 0x9f)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000e80 0x45 (by decide) 2 (.base 9 (.d8 0x9f)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xe84 (h : Cursor hex4Code origin s 0xe84) :
    ∃ t, Cursor hex4Code origin t 0xe88 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 10).toNat ≤ 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe88
    (cmp_r8_imm8_rex_effect_step 0x100000e84 0x41 0xfa 0x5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000e84 0x41 0xfa 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 10) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xe88 [DataModel σ] (h : Cursor hex4Code origin s 0xe88) :
    ∃ t, Cursor hex4Code origin t (if cond s 7 then 0xea0 else 0xe8a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xea0 else 0xe8a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e88) (jcc_rel8_effect_step 0x100000e88 7 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e88) (jcc_rel8_effect_exact 0x100000e88 7 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xea0 else pcAt 0xe8a) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xe8a (h : Cursor hex4Code origin s 0xe8a) :
    ∃ t, Cursor hex4Code origin t 0xe8d ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe8d
    (add_r32_r32_rex_effect_step 0x100000e8a 0x44 0xc9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000e8a 0x44 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xe8d (h : Cursor hex4Code origin s 0xe8d) :
    ∃ t, Cursor hex4Code origin t 0xe90 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + (-87#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe90
    (add_r32_imm8_effect_step 0x100000e8d 0xc1 0xa9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000e8d 0xc1 0xa9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xe90 [DataModel σ] [StackModel σ] (h : Cursor hex4Code origin s 0xe90) :
    ∃ t, Cursor hex4Code origin t 0xeb0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xeb0
    (jmp_rel8_effect_step_data 0x100000e90 0x1e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000e90 0x1e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xea0 (h : Cursor hex4Code origin s 0xea0) :
    ∃ t, Cursor hex4Code origin t 0xea4 ∧
      gpr t = setReg (gpr s) 10 (((gpr s 9 + (-65#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xea4
    (lea_r32_rex_effect_step 0x100000ea0 0x45 (by decide) 2 (.base 9 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000ea0 0x45 (by decide) 2 (.base 9 (.d8 0xbf)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xea4 (h : Cursor hex4Code origin s 0xea4) :
    ∃ t, Cursor hex4Code origin t 0xea8 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 10).toNat ≤ 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xea8
    (cmp_r8_imm8_rex_effect_step 0x100000ea4 0x41 0xfa 0x5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000ea4 0x41 0xfa 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 10) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xea8 [DataModel σ] (h : Cursor hex4Code origin s 0xea8) :
    ∃ t, Cursor hex4Code origin t (if cond s 7 then 0xed1 else 0xeaa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xed1 else 0xeaa)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ea8) (jcc_rel8_effect_step 0x100000ea8 7 0x27) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ea8) (jcc_rel8_effect_exact 0x100000ea8 7 0x27) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xed1 else pcAt 0xeaa) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xeaa (h : Cursor hex4Code origin s 0xeaa) :
    ∃ t, Cursor hex4Code origin t 0xead ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xead
    (add_r32_r32_rex_effect_step 0x100000eaa 0x44 0xc9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000eaa 0x44 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xead (h : Cursor hex4Code origin s 0xead) :
    ∃ t, Cursor hex4Code origin t 0xeb0 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 + (-55#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xeb0
    (add_r32_imm8_effect_step 0x100000ead 0xc1 0xc9 (by decide) (by decide))
    (add_r32_imm8_effect_exact 0x100000ead 0xc1 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xeb0 (h : Cursor hex4Code origin s 0xeb0) :
    ∃ t, Cursor hex4Code origin t 0xeb3 ∧
      gpr t = setReg (gpr s) 9 (mergeGPR 8 1 (gpr s 9)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xeb3
    (mov_r8_imm8_rex_effect_step 0x100000eb0 0x41 (by decide) 0xb1 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100000eb0 0x41 (by decide) 0xb1 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem xeb3 (h : Cursor hex4Code origin s 0xeb3) :
    ∃ t, Cursor hex4Code origin t 0xeb6 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 9 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xeb6
    (test_r8_r8_rex_effect_step 0x100000eb3 0x45 0xc9 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000eb3 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 9 &&& octet s 9) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xeb6 [DataModel σ] (h : Cursor hex4Code origin s 0xeb6) :
    ∃ t, Cursor hex4Code origin t (if cond s 4 then 0xed9 else 0xeb8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xed9 else 0xeb8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000eb6) (jcc_rel8_effect_step 0x100000eb6 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000eb6) (jcc_rel8_effect_exact 0x100000eb6 4 0x21) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xed9 else pcAt 0xeb8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xeb8 (h : Cursor hex4Code origin s 0xeb8) :
    ∃ t, Cursor hex4Code origin t 0xebc ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 8).toNat < 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xebc
    (cmp_r32_imm8_rex_effect_step 0x100000eb8 0x41 0xf8 0x3 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000eb8 0x41 0xf8 0x3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) 3 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem xebc (h : Cursor hex4Code origin s 0xebc) :
    ∃ t, Cursor hex4Code origin t 0xec0 ∧
      gpr t = setReg (gpr s) 9 (((gpr s 8 + 1).setWidth 32).setWidth 64) ∧
      cond t 3 = cond s 3 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xec0
    (lea_r32_rex_effect_step 0x100000ebc 0x45 (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000ebc 0x45 (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 9) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xec0 (h : Cursor hex4Code origin s 0xec0) :
    ∃ t, Cursor hex4Code origin t 0xec3 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (if cond s 3 then 1 else 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xec3
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000ec0 3 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000ec0 3 0xc2 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xec3 (h : Cursor hex4Code origin s 0xec3) :
    ∃ t, Cursor hex4Code origin t 0xec6 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xec6
    (inc_r64_effect_step 0x100000ec3 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000ec3 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xec6 (h : Cursor hex4Code origin s 0xec6) :
    ∃ t, Cursor hex4Code origin t 0xec9 ∧
      gpr t = setReg (gpr s) 8 ((dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xec9
    (mov_r32_r32_rex_effect_step 0x100000ec6 0x45 0xc8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000ec6 0x45 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xec9 (h : Cursor hex4Code origin s 0xec9) :
    ∃ t, Cursor hex4Code origin t 0xecd ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 9 == 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xecd
    (cmp_r32_imm8_rex_effect_step 0x100000ec9 0x41 0xf9 0x4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000ec9 0x41 0xf9 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 9) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xecd [DataModel σ] (h : Cursor hex4Code origin s 0xecd) :
    ∃ t, Cursor hex4Code origin t (if cond s 5 then 0xe60 else 0xecf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xe60 else 0xecf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ecd) (jcc_rel8_effect_step 0x100000ecd 5 0x91) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ecd) (jcc_rel8_effect_exact 0x100000ecd 5 0x91) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xe60 else pcAt 0xecf) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xecf [DataModel σ] [StackModel σ] (h : Cursor hex4Code origin s 0xecf) :
    ∃ t, Cursor hex4Code origin t 0xed9 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xed9
    (jmp_rel8_effect_step_data 0x100000ecf 0x8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000ecf 0x8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xed1 (h : Cursor hex4Code origin s 0xed1) :
    ∃ t, Cursor hex4Code origin t 0xed4 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 ^^^ dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xed4
    (xor_r32_r32_rex_effect_step 0x100000ed1 0x45 0xc9 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000ed1 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xed4 (h : Cursor hex4Code origin s 0xed4) :
    ∃ t, Cursor hex4Code origin t 0xed7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 9 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xed7
    (test_r8_r8_rex_effect_step 0x100000ed4 0x45 0xc9 (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000ed4 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 9 &&& octet s 9) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem xed7 [DataModel σ] (h : Cursor hex4Code origin s 0xed7) :
    ∃ t, Cursor hex4Code origin t (if cond s 5 then 0xeb8 else 0xed9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xeb8 else 0xed9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ed7) (jcc_rel8_effect_step 0x100000ed7 5 0xdf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ed7) (jcc_rel8_effect_exact 0x100000ed7 5 0xdf) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xeb8 else pcAt 0xed9) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xed9 (h : Cursor hex4Code origin s 0xed9) :
    ∃ t, Cursor hex4Code origin t 0xedb ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xedb
    (xor_r32_r32_effect_step 0x100000ed9 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000ed9 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xedb (h : Cursor hex4Code origin s 0xedb) :
    ∃ t, Cursor hex4Code origin t 0xede ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 2 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xede
    (test_r8_imm8_low_effect_step 0x100000edb 0xc2 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x100000edb 0xc2 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

private theorem xede [DataModel σ] (h : Cursor hex4Code origin s 0xede) :
    ∃ t, Cursor hex4Code origin t (if cond s 4 then 0xee7 else 0xee0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xee7 else 0xee0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ede) (jcc_rel8_effect_step 0x100000ede 4 0x7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ede) (jcc_rel8_effect_exact 0x100000ede 4 0x7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xee7 else pcAt 0xee0) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xee2 (h : Cursor hex4Code origin s 0xee2) :
    ∃ t, Cursor hex4Code origin t 0xee7 ∧
      gpr t = setReg (gpr s) 0 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xee7
    (mov_r32_imm32_effect_step 0x100000ee2 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000ee2 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [Bindings] in
theorem packDigit (v : Nat) (b : UInt8) (k : Nat) (small : k ≤ b.toNat) :
    ((((BitVec.ofNat 32 v <<< 4) + BitVec.ofNat 32 b.toNat).setWidth 64).setWidth 32 +
      -BitVec.ofNat 32 k).setWidth 64 = (BitVec.ofNat 32 (16*v+(b.toNat-k))).setWidth 64 := by
  have le : k < 2^32 := by have := b.toNat_lt; omega
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,
    BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.ofNat_sub_ofNat_of_le _ _ le small,
    BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add, Nat.mul_comm 16 v,BitVec.ofNat_mul]
  rfl

omit [Bindings] in
theorem leChecks : ∀ b : UInt8,
    let x := (b.toBitVec.setWidth 64)
    ((!decide (((((x + (-48#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 9)) =
      !decide (b - 48 ≤ 9)) ∧
    ((!decide (((((x + (-97#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) =
      !decide (b - 97 ≤ 5)) ∧
    ((!decide (((((x + (-65#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) =
      !decide (b - 65 ≤ 5)) ∧
    (b - 48 ≤ 9 → 48 ≤ b.toNat) ∧ (b - 97 ≤ 5 → 87 ≤ b.toNat) ∧
    (b - 65 ≤ 5 → 55 ≤ b.toNat) := by decide

omit [Bindings] in
theorem widenByte : ∀ b : UInt8, (b.toBitVec.setWidth 64).setWidth 32 =
    BitVec.ofNat 32 b.toNat := by decide

variable [DataModel σ] [StackModel σ]

private theorem classifyDigit {v : Nat} {b : UInt8} (h : Cursor hex4Code origin s 0xe6b)
    (byte : gpr s 9 = b.toBitVec.setWidth 64)
    (shifted : dword s 1 = BitVec.ofNat 32 v <<< 4) :
    ∃ t, Cursor hex4Code origin t (if (digitValue b).isSome then 0xeb0 else 0xed1) ∧
      (∀ j, j ≠ 1 → j ≠ 10 → gpr t j = gpr s j) ∧
      (∀ d, digitValue b = some d → gpr t 1 = (BitVec.ofNat 32 (16*v+d)).setWidth 64) := by
  obtain ⟨c1,c2,c3,l1,l2,l3⟩ := leChecks b
  obtain ⟨a,pa,ga⟩ := xe6b h
  obtain ⟨c,pc,gc,fc⟩ := xe6f pa
  obtain ⟨e,pe,ge⟩ := xe73 pc
  have f1 : cond c 7 = !decide (b - 48 ≤ 9) := by
    rw [fc,octet,ga,byte]; exact c1
  rw [f1] at pe
  unfold digitValue
  by_cases one : b - 48 ≤ 9
  · rw [ite_eq_left one]
    rw [decide_eq_true one] at pe
    obtain ⟨i,pi,gi⟩ := xe75 pe
    obtain ⟨j,pj,gj⟩ := xe78 pi
    obtain ⟨t,pt,gt⟩ := xe7b pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword e 1 = BitVec.ofNat 32 v <<< 4 := by rw [dword,ge,gc,ga]; exact shifted
      have dig : dword e 9 = BitVec.ofNat 32 b.toNat := by
        rw [dword,ge,gc,ga]; change (gpr s 9).setWidth 32 = _; rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 48 (l1 one)
  rw [ite_eq_right one]
  rw [decide_eq_false one] at pe
  obtain ⟨f,pf,gf⟩ := xe80 pe
  obtain ⟨g,pg,gg,fg⟩ := xe84 pf
  obtain ⟨k,pk,gk⟩ := xe88 pg
  have f2 : cond g 7 = !decide (b - 97 ≤ 5) := by
    rw [fg,octet,gf,ge,gc,ga]
    change (!decide (((((gpr s 9 + (-97#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) = _
    rw [byte]; exact c2
  rw [f2] at pk
  by_cases two : b - 97 ≤ 5
  · rw [ite_eq_left two]
    rw [decide_eq_true two] at pk
    obtain ⟨i,pi,gi⟩ := xe8a pk
    obtain ⟨j,pj,gj⟩ := xe8d pi
    obtain ⟨t,pt,gt⟩ := xe90 pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,gk,gg,gf,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword k 1 = BitVec.ofNat 32 v <<< 4 := by rw [dword,gk,gg,gf,ge,gc,ga]; exact shifted
      have dig : dword k 9 = BitVec.ofNat 32 b.toNat := by
        rw [dword,gk,gg,gf,ge,gc,ga]; change (gpr s 9).setWidth 32 = _; rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 87 (l2 two)
  rw [ite_eq_right two]
  rw [decide_eq_false two] at pk
  obtain ⟨l,pl,gl⟩ := xea0 pk
  obtain ⟨m,pm,gm,fm⟩ := xea4 pl
  obtain ⟨n,pn,gn⟩ := xea8 pm
  have f3 : cond m 7 = !decide (b - 65 ≤ 5) := by
    rw [fm,octet,gl,gk,gg,gf,ge,gc,ga]
    change (!decide (((((gpr s 9 + (-65#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) = _
    rw [byte]; exact c3
  rw [f3] at pn
  by_cases three : b - 65 ≤ 5
  · rw [ite_eq_left three]
    rw [decide_eq_true three] at pn
    obtain ⟨i,pi,gi⟩ := xeaa pn
    obtain ⟨t,pt,gt⟩ := xead pi
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gi,gn,gm,gl,gk,gg,gf,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword n 1 = BitVec.ofNat 32 v <<< 4 := by
        rw [dword,gn,gm,gl,gk,gg,gf,ge,gc,ga]; exact shifted
      have dig : dword n 9 = BitVec.ofNat 32 b.toNat := by
        rw [dword,gn,gm,gl,gk,gg,gf,ge,gc,ga]
        change (gpr s 9).setWidth 32 = _
        rw [byte,widenByte]
      rw [gt,dword,gi,low,dig]
      exact packDigit v b 55 (l3 three)
  · rw [ite_eq_right three]
    rw [decide_eq_false three] at pn
    refine ⟨n,pn,?_,by intro d eq; cases eq⟩
    intro r _ r10
    rw [gn,gm,gl,gk,gg,gf,ge,gc,ga]
    simp only [setReg,ite_eq_right r10]

private def Unchanged (s t : X86.State σ) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → gpr t j = gpr s j

omit [Bindings] in
theorem countFacts : ∀ k : Fin 4,
    let x := BitVec.ofNat 64 k.val
    let y := ((x + 1).setWidth 32).setWidth 64
    ((!decide ((x.setWidth 32).toNat < 3)) = decide (k.val = 3)) ∧
    ((!(y.setWidth 32 == 4)) = !decide (k.val = 3)) ∧
    (y.setWidth 32).setWidth 64 = BitVec.ofNat 64 (k.val + 1) := by decide

private theorem incrementDigit {k : Nat} (small : k < 4)
    (h : Cursor hex4Code origin s 0xeb0)
    (count : gpr s 8 = BitVec.ofNat 64 k) (zero : gpr s 2 = 0) :
    ∃ t, Cursor hex4Code origin t (if k = 3 then 0xed9 else 0xe60) ∧
      Unchanged s t ∧ gpr t 0 = gpr s 0 + 1 ∧ gpr t 1 = gpr s 1 ∧
      gpr t 2 = (if k = 3 then 1 else 0) ∧ gpr t 8 = BitVec.ofNat 64 (k+1) := by
  obtain ⟨a,pa,ga⟩ := xeb0 h
  obtain ⟨c,pc,gc,fc⟩ := xeb3 pa
  obtain ⟨d,pd,gd⟩ := xeb6 pc
  have pass : cond c 4 = false := by
    rw [fc,octet,ga]
    change ((mergeGPR 8 1 (gpr s 9)).setWidth 8 == 0) = false
    rw [setWidth_mergeGPR8]; rfl
  rw [pass] at pd
  obtain ⟨e,pe,ge,fe⟩ := xeb8 pd
  obtain ⟨f,pf,gf,ff⟩ := xebc pe
  obtain ⟨g,pg,gg⟩ := xec0 pf
  obtain ⟨i,pi,gi⟩ := xec3 pg
  obtain ⟨j,pj,gj⟩ := xec6 pi
  obtain ⟨l,pl,gl,fl⟩ := xec9 pj
  obtain ⟨m,pm,gm⟩ := xecd pl
  obtain ⟨one,two,inc⟩ := countFacts ⟨k,small⟩
  have eq : gpr d 8 = BitVec.ofNat 64 k := by rw [gd,gc,ga]; exact count
  have done : cond f 3 = decide (k = 3) := by rw [ff,fe,dword,eq]; exact one
  have tmp : dword j 9 = ((((BitVec.ofNat 64 k + 1).setWidth 32).setWidth 64).setWidth 32) := by
    rw [dword,gj,gi,gg,gf,ge,eq]
    rfl
  have back : cond l 5 = !decide (k = 3) := by rw [fl,tmp]; exact two
  have keep : Unchanged s m := by
    intro r h0 _ h2 h8 h9 _
    rw [gm,gl,gj,gi,gg,gf,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right h0,ite_eq_right h2,ite_eq_right h8,ite_eq_right h9]
  have addr : gpr m 0 = gpr s 0 + 1 := by rw [gm,gl,gj,gi,gg,gf,ge,gd,gc,ga]; rfl
  have value : gpr m 1 = gpr s 1 := by rw [gm,gl,gj,gi,gg,gf,ge,gd,gc,ga]; rfl
  have flag : gpr m 2 = (if k = 3 then 1 else 0) := by
    rw [gm,gl,gj,gi,gg,done,gf,ge,gd,gc,ga]
    change mergeGPR 8 (if decide (k = 3) then 1 else 0) (gpr s 2) = _
    simp only [zero,decide_eq_true_eq]
    split <;> rfl
  have count' : gpr m 8 = BitVec.ofNat 64 (k+1) := by
    rw [gm,gl,gj]
    change (dword i 9).setWidth 64 = _
    rw [dword,gi,gg,gf,ge,eq]
    exact inc
  rw [back] at pm
  by_cases last : k = 3
  · rw [decide_eq_true last] at pm
    obtain ⟨t,pt,gt⟩ := xecf pm
    rw [ite_eq_left last]
    refine ⟨t,pt,?_,?_⟩
    · intro r r0 r1 r2 r8 r9 r10
      rw [gt,keep r r0 r1 r2 r8 r9 r10]
    · rw [gt]
      exact ⟨addr,value,flag,count'⟩
  · rw [decide_eq_false last] at pm
    rw [ite_eq_right last]
    exact ⟨m,pm,keep,addr,value,flag,count'⟩

omit [StackModel σ] in
private theorem invalidDigit (h : Cursor hex4Code origin s 0xed1) (zero : gpr s 2 = 0) :
    ∃ t, Cursor hex4Code origin t 0xed9 ∧ Unchanged s t ∧ gpr t 2 = 0 := by
  obtain ⟨a,pa,ga⟩ := xed1 h
  obtain ⟨c,pc,gc,fc⟩ := xed4 pa
  obtain ⟨d,pd,gd⟩ := xed7 pc
  rw [BitVec.xor_self] at ga
  have done : cond c 5 = false := by rw [fc,octet,ga]; rfl
  rw [done] at pd
  refine ⟨d,pd,?_,?_⟩
  · intro r _ _ _ _ r9 _
    rw [gd,gc,ga]
    exact ite_eq_right r9
  · rw [gd,gc,ga]; exact zero

def startPtr (s : X86.State σ) := memLoad s.external (gpr s 7) 64
def inputPtr (s : X86.State σ) (k : Nat) := startPtr s + BitVec.ofNat 64 k

def afterDigits (s : X86.State σ) : Nat → σ
  | 0 => memStore s.external (pushAddr s) (gpr s 5)
  | k+1 => memStore (afterDigits s k) (gpr s 7) (inputPtr s (k+1))

def hexStores (s : X86.State σ) (k : Nat) (out : Option Nat) : σ :=
  match out with
  | none => afterDigits s k
  | some v => memStore (afterDigits s k) (gpr s 6) (BitVec.ofNat 32 v)

omit [Bindings] translation events in
private theorem input_next (s : X86.State σ) (k : Nat) :
    inputPtr s (k+1) = inputPtr s k + 1 := by
  rw [inputPtr,inputPtr,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

structure HexLayout (s : X86.State σ) (raw : Bytes) : Prop where
  first : DataReadable s (gpr s 7) 8
  last : DataReadable s (gpr s 7 + 8) 8
  size : (memLoad s.external (gpr s 7 + 8) 64 - startPtr s).toNat = raw.length
  bound : raw.length < 2^63
  returnReadable : DataReadable s (stackPtr s) 8
  spill : DataWritable s (pushAddr s) 8
  savedCursor : memLoad (afterDigits s 0) (gpr s 7) 64 = startPtr s
  readCursor : ∀ t : X86.State σ, t.external = afterDigits s 0 → DataReadable t (gpr s 7) 8
  code : ∀ k, k ≤ 4 → ∀ t : X86.State σ, t.external = afterDigits s k → CodeIn hex4Code.code t
  cursor : ∀ k, k < 4 → ∀ t : X86.State σ, t.external = afterDigits s k → DataWritable t (gpr s 7) 8
  input : ∀ k, k < 4 → ∀ b, raw[k]? = some b → ∀ t : X86.State σ, t.external = afterDigits s (k+1) →
    DataReadable t (inputPtr s k) 1 ∧ memLoad t.external (inputPtr s k) 8 = b.toBitVec
  output : ∀ t : X86.State σ, t.external = afterDigits s 4 → DataWritable t (gpr s 6) 4
  restore : ∀ k, k ≤ 4 → ∀ result : Option Nat, ∀ t : X86.State σ,
    t.external = hexStores s k result →
    CodeIn hex4Code.code t ∧ DataReadable t (pushAddr s) 8 ∧ DataReadable t (stackPtr s) 8 ∧
    memLoad t.external (pushAddr s) 64 = gpr s 5 ∧ memLoad t.external (stackPtr s) 64 = stackTop s
  target : (stackTop s).toNat < memoryLimit σ

private def fixedRegs : List Reg := [3,6,7,12,13,14,15]

private structure AtHex (s t : X86.State σ) (pc k : Nat) : Prop extends Binary.Site hex4Code t pc where
  path : LocalPath hex4Code s t
  mem : t.external = afterDigits s k
  sp : stackPtr t = pushAddr s
  fixed : ∀ j ∈ fixedRegs, gpr t j = gpr s j

private structure Iterating (s t : X86.State σ) (k v : Nat) : Prop extends AtHex s t 0xe60 k where
  address : gpr t 0 = inputPtr s (k+1)
  accum : dword t 1 = BitVec.ofNat 32 v
  zero : gpr t 2 = 0
  count : gpr t 8 = BitVec.ofNat 64 k

private structure Finished (s t : X86.State σ) (k : Nat) (res : Option Nat) : Prop
    extends AtHex s t 0xed9 k where
  le : k ≤ 4
  flag : gpr t 2 = if res.isSome then 1 else 0
  value : ∀ v, res = some v → k = 4 ∧ dword t 1 = BitVec.ofNat 32 v

omit [StackModel σ] [DataModel σ] in
private theorem AtHex.later {i j k : Nat} (h : AtHex s t i k) (p : Cursor hex4Code t u j)
    (same : Unchanged t u) : AtHex s u j k := by
  refine ⟨p.toSite,h.path.join p.route,p.mem.trans h.mem,?_,?_⟩
  · exact (same 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  · intro r hr
    have good : ∀ x ∈ fixedRegs, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 := by decide
    obtain ⟨a,b,c,d,e,f⟩ := good r hr
    exact (same r a b c d e f).trans (h.fixed r hr)

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem unchg_trans {a b c : X86.State σ} (h : Unchanged a b) (g : Unchanged b c) :
    Unchanged a c := fun j x y z u v w => (g j x y z u v w).trans (h j x y z u v w)

private theorem hexIteration {raw : Bytes} {k v : Nat} {b : UInt8}
    (layout : HexLayout s raw) (h : Iterating s t k v) (small : k < 4) (byte : raw[k]? = some b) :
    ∃ u, match digitValue b with
      | none => Finished s u (k+1) none
      | some d => if k = 3 then Finished s u (k+1) (some (16*v+d))
                  else Iterating s u (k+1) (16*v+d) := by
  have ptr := h.fixed 7 (by decide)
  have wr : DataWritable t (gpr t 7 + 0) 8 := by
    rw [ptr]
    simpa using layout.cursor k small t h.mem
  obtain ⟨a,w⟩ := xe60 h.toSite wr
  have mem : a.external = afterDigits s (k+1) := by
    rw [w.mem,ptr,h.address,afterDigits]
    simp [h.mem]
  have a0 : AtHex s a 0xe63 (k+1) := by
    refine ⟨⟨w.ready,w.rip,h.wide,layout.code _ small a mem⟩,
      h.path.join (w.path h.toSite.tracked),mem,?_,?_⟩
    · change gpr a 4 = _
      rw [w.regs]; exact h.sp
    · rw [w.regs]; exact h.fixed
  obtain ⟨rd,contents⟩ := layout.input k small b byte a mem
  have address : gpr a 0 + (-1#64) = inputPtr s k := by
    rw [w.regs,h.address,input_next,BitVec.add_neg_eq_sub]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨c,pc,gc⟩ := xe63 a0.toSite.tracked (address.symm ▸ rd)
  rw [address,contents] at gc
  obtain ⟨e,pe,ge⟩ := xe68 pc
  have cur : dword c 1 = BitVec.ofNat 32 v := by rw [dword,gc,w.regs]; exact h.accum
  have shifted : dword e 1 = BitVec.ofNat 32 v <<< 4 := by
    rw [dword,ge,cur]
    change ((BitVec.ofNat 32 v <<< 4).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have x : gpr e 9 = b.toBitVec.setWidth 64 := by rw [ge,gc]; rfl
  obtain ⟨f,pf,kf,value⟩ := classifyDigit pe x shifted
  have preserve : Unchanged a f := by
    intro j _ h1 _ _ h9 h10
    rw [kf j h1 h10,ge,gc]
    simp only [setReg,ite_eq_right h1,ite_eq_right h9]
  have zero : gpr f 2 = 0 := by rw [kf 2 (by decide) (by decide),ge,gc,w.regs]; exact h.zero
  cases dig : digitValue b with
  | none =>
    rw [dig] at pf
    obtain ⟨u,pu,ku,z⟩ := invalidDigit pf zero
    exact ⟨u,a0.later pu (unchg_trans preserve ku),small,z,by intro v eq; cases eq⟩
  | some d =>
    rw [dig] at pf
    have count : gpr f 8 = BitVec.ofNat 64 k := by
      rw [kf 8 (by decide) (by decide),ge,gc,w.regs]; exact h.count
    obtain ⟨u,pu,ku,addr,acc,flag,num⟩ := incrementDigit small pf count zero
    have step := a0.later pu (unchg_trans preserve ku)
    have result : dword u 1 = BitVec.ofNat 32 (16*v+d) := by
      rw [dword,acc,value d dig,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    refine ⟨u,?_⟩
    dsimp only
    by_cases last : k = 3
    · rw [ite_eq_left last] at step flag ⊢
      exact ⟨step,small,flag,by intro v eq; cases eq; exact ⟨by omega,result⟩⟩
    · rw [ite_eq_right last] at step flag ⊢
      refine ⟨step,?_,result,flag,num⟩
      rw [addr,kf 0 (by decide) (by decide),ge,gc,w.regs,input_next (k := k+1)]
      exact congrArg (· + 1) h.address

private theorem fourDigits {raw : Bytes} (layout : HexLayout s raw)
    (h : Iterating s t 0 0) (enough : 4 ≤ raw.length) :
    ∃ u, Finished s u (raw.length - (hex4 raw).rest.length) (hex4 raw).written := by
  rw [hex4,ite_eq_right (Nat.not_lt_of_ge enough)]
  match raw with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a :: b :: c :: d :: rest =>
    obtain ⟨u,hu⟩ := hexIteration layout h (by decide) (b := a) rfl
    cases e : digitValue a with
    | none =>
      rw [e] at hu
      simp only [hexLoop,e,List.length_cons]
      exact ⟨u,by rw [show rest.length+1+1+1+1-(rest.length+1+1+1) = 1 by omega]; exact hu⟩
    | some x =>
      rw [e] at hu
      obtain ⟨v,hv⟩ := hexIteration layout hu (by decide) (b := b) rfl
      cases f : digitValue b with
      | none =>
        rw [f] at hv
        simp only [hexLoop,e,f,List.length_cons]
        exact ⟨v,by rw [show rest.length+1+1+1+1-(rest.length+1+1) = 2 by omega]; exact hv⟩
      | some y =>
        rw [f] at hv
        obtain ⟨w,hw⟩ := hexIteration layout hv (by decide) (b := c) rfl
        cases g : digitValue c with
        | none =>
          rw [g] at hw
          simp only [hexLoop,e,f,g,List.length_cons]
          exact ⟨w,by rw [show rest.length+1+1+1+1-(rest.length+1) = 3 by omega]; exact hw⟩
        | some z =>
          rw [g] at hw
          obtain ⟨q,hq⟩ := hexIteration layout hw (by decide) (b := d) rfl
          cases j : digitValue d <;> rw [j] at hq <;>
            simp only [hexLoop,e,f,g,j,List.length_cons] <;>
            exact ⟨q,by rw [show rest.length+1+1+1+1-rest.length = 4 by omega]; exact hq⟩

private theorem hexStart {raw : Bytes} (layout : HexLayout s raw)
    (h : Binary.Site hex4Code s 0xe30) (enough : 4 ≤ raw.length) :
    ∃ t, Iterating s t 0 0 := by
  have first := layout.first
  have last := layout.last
  have short := layout.size
  unfold startPtr at short
  obtain ⟨a,ha,ea⟩ := ToolsTrace.exec h.tracked 0xe34
    (mov_r64_m64_effect_step_data 0x100000e30 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000e30 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,last⟩ rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 8) 64) := by
    refine written (t := a) (s := s) (d := 1) ea.writes ?_
    intro j ne
    exact ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  have rd : DataReadable a (gpr a 7 + 0) 8 := by
    rw [ga]
    change DataReadable a (gpr s 7 + 0#64) 8
    rw [BitVec.add_zero]
    exact first.of_external_eq ha.mem
  obtain ⟨b,hb,eb⟩ := ToolsTrace.exec ha 0xe37
    (sub_r64_m64_effect_step_data 0x100000e34 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (sub_r64_m64_effect_exact_data 0x100000e34 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨ha.rip,rd⟩ rfl rfl rfl rfl
  have gb : gpr b = setReg (gpr a) 1 (gpr a 1 - memLoad a.external (gpr a 7 + 0) 64) := by
    refine written (t := b) (s := a) (d := 1) eb.writes ?_
    intro j ne
    exact eb.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨c,hc,ec⟩ := ToolsTrace.exec hb 0xe39
    (xor_r32_r32_effect_step 0x100000e37 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000e37 0xc0 (by decide))
    hb.rip rfl rfl rfl rfl
  have gc : gpr c = setReg (gpr b) 0 ((dword b 0 ^^^ dword b 0).setWidth 64) := by
    refine written (t := c) (s := b) (d := 0) ec.writes ?_
    intro j ne
    exact ec.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  rw [BitVec.xor_self] at gc
  have less : (gpr c 1).toNat = raw.length := by
    rw [gc,gb,ga,ha.mem]
    change (memLoad s.external (gpr s 7 + 8) 64 - memLoad s.external (gpr s 7 + 0#64) 64).toNat = _
    rw [BitVec.add_zero]
    exact short
  obtain ⟨d,hd,ed⟩ := ToolsTrace.exec hc 0xe3d
    (cmp_r64_imm8_effect_step 0x100000e39 0x48 0xf9 4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000e39 0x48 0xf9 4 (by decide) (by decide) (by decide))
    hc.rip rfl rfl rfl rfl
  have gd : gpr d = gpr c :=
    funext fun j => ed.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have flag : cond d 12 = false := by
    have f : CoreTransfer.status d = cmpSpec (gpr c 1) 4 := sameFlags ed.flags

    rw [CoreTransfer.cond,f,condHolds_12,Refine.cmpSpec_lt]
    have pos : (gpr c 1).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt,less]
      have := layout.bound
      omega
    rw [BitVec.toInt_eq_toNat_of_msb pos,less,show (4 : BitVec 64).toInt = 4 by rfl]
    exact decide_eq_false (by omega)
  obtain ⟨u,hu,eu⟩ := ToolsTrace.exec hd 0xe43
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e3d)
      (jcc_rel32_effect_step 0x100000e3d 12 0xa5)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e3d)
      (jcc_rel32_effect_exact 0x100000e3d 12 0xa5)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    hd.rip rfl rfl rfl
    (by change (if cond d 12 then pcAt 0xee8 else pcAt 0xe43) = _
        rw [flag]; rfl)
  have gu : gpr u = gpr d :=
    funext fun j => eu.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have sp : stackPtr u = stackPtr s := by
    change gpr u 4 = gpr s 4
    rw [gu,gd,gc,gb,ga]
    rfl

  have stable : ∀ r, r ≠ 0 → r ≠ 1 → gpr u r = gpr s r := by
    intro r r0 r1
    rw [gu,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right r0,ite_eq_right r1]
  have push : pushAddr u = pushAddr s := by rw [pushAddr,pushAddr,sp]
  obtain ⟨q,w⟩ := ToolsTrace.pushReg hu.toSite (by rw [push]; exact layout.spill.of_external_eq hu.mem)
    0xe44 5 1 (push_r64_effect_step_data 0x100000e43 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000e43 0x55 (by decide)) rfl rfl rfl
  have mem : q.external = afterDigits s 0 := by
    rw [w.mem,push,hu.mem,stable 5 (by decide) (by decide),afterDigits]
  have enter : Binary.Site hex4Code q 0xe44 :=
    ⟨w.ready,w.rip,h.wide,layout.code 0 (by decide) q mem⟩
  obtain ⟨f,pf,gf⟩ := xe44 enter.tracked
  have cur : gpr f 7 + 0 = gpr s 7 := by
    rw [gf]
    change gpr q 7 + 0#64 = _
    rw [BitVec.add_zero,w.keep 7 (by decide),stable 7 (by decide) (by decide)]
  obtain ⟨g,pg,gg⟩ := xe47 pf (by rw [cur]; exact layout.readCursor f (pf.mem.trans mem))
  rw [cur,pf.mem,mem,layout.savedCursor] at gg
  obtain ⟨i,pi,gi⟩ := xe4a pg
  obtain ⟨j,pj,gj⟩ := xe4d pi
  obtain ⟨l,pl,gl⟩ := xe4f pj
  obtain ⟨m,pm,gm⟩ := xe52 pl
  obtain ⟨t,pt,gt⟩ := xe54 pm
  rw [BitVec.xor_self] at gj gl gm
  have path : LocalPath hex4Code s t :=
    hu.route.join (.cons (by rw [Member,hu.rip]; decide) w.trace pt.route)
  have stack : stackPtr t = pushAddr s := by
    change gpr t 4 = _
    rw [gt,gm,gl,gj,gi,gg,gf]
    exact w.sp.trans push
  have fixed : ∀ r ∈ fixedRegs, gpr t r = gpr s r := by
    intro r hr
    obtain ⟨h0,h1,h2,h4,h5,h8⟩ :=
      (show ∀ r ∈ fixedRegs, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 8 by decide) r hr
    rw [gt,gm,gl,gj,gi,gg,gf]
    simp only [setReg,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h5,ite_eq_right h8]
    exact (w.keep r (by simpa using h4)).trans (stable r h0 h1)
  refine ⟨t,⟨pt.toSite,path,pt.mem.trans mem,stack,fixed⟩,?_,?_,?_,?_⟩
  · rw [gt,gm,gl,gj,gi,gg]; rfl
  · rw [dword,gt,gm]; rfl
  · rw [gt,gm,gl,gj]; rfl
  · rw [gt,gm,gl]; rfl

private structure HexPop (s t : X86.State σ) (k : Nat) (res : Option Nat) : Prop
    extends Binary.Site hex4Code t 0xee7 where
  path : LocalPath hex4Code s t
  mem : t.external = hexStores s k res
  sp : stackPtr t = pushAddr s
  saved : ∀ j ∈ fixedRegs, gpr t j = gpr s j
  value : gpr t 0 = if res.isSome then 1 else 0

omit [StackModel σ] in
private theorem hexOutput {raw : Bytes} (layout : HexLayout s raw) {k : Nat} {res : Option Nat}
    (h : Finished s t k res) : ∃ u, HexPop s u k res := by
  obtain ⟨a,pa,ga⟩ := xed9 h.toSite.tracked
  rw [BitVec.xor_self] at ga
  obtain ⟨c,pc,gc,fc⟩ := xedb pa
  obtain ⟨d,pd,gd⟩ := xede pc
  have test : cond c 4 = !res.isSome := by
    rw [fc,octet,ga]
    change (((gpr t 2).setWidth 8 &&& 1) == 0) = _
    rw [h.flag]
    generalize res.isSome = y
    cases y <;> decide
  rw [test] at pd
  have sp : stackPtr d = pushAddr s := by
    change gpr d 4 = _
    rw [gd,gc,ga]; exact h.sp
  have saved : ∀ j ∈ fixedRegs, gpr d j = gpr s j := by
    intro j hj
    have h0 := (show ∀ j ∈ fixedRegs, j ≠ 0 by decide) j hj
    rw [gd,gc,ga,setReg,ite_eq_right h0,h.fixed j hj]
  cases res with
  | none =>
    exact ⟨d,pd.toSite,h.path.join pd.route,pd.mem.trans h.mem,sp,saved,by rw [gd,gc,ga]; rfl⟩
  | some v =>
    change Cursor hex4Code t d 0xee0 at pd
    obtain ⟨len,val⟩ := h.value v rfl
    subst k
    have buf : gpr d 6 + 0 = gpr s 6 := by
      rw [saved 6 (by decide)]; exact BitVec.add_zero _
    have store : DataWritable d (gpr d 6 + 0) 4 := by
      rw [buf]; exact layout.output d (pd.mem.trans h.mem)
    obtain ⟨e,w⟩ := xee0 pd.toSite store
    have v' : dword d 1 = BitVec.ofNat 32 v := by rw [dword,gd,gc,ga]; exact val
    have mem : e.external = hexStores s 4 (some v) := by
      rw [w.mem,buf,v',pd.mem,h.mem,hexStores]
    have step : Binary.Site hex4Code e 0xee2 :=
      ⟨w.ready,w.rip,h.wide,(layout.restore 4 (by decide) (some v) e mem).1⟩
    obtain ⟨f,pf,gf⟩ := xee2 step.tracked
    refine ⟨f,pf.toSite,(h.path.join (w.path pd)).join pf.route,pf.mem.trans mem,?_,?_,?_⟩
    · change gpr f 4 = _
      rw [gf,w.regs]; exact sp
    · intro j hj
      have h0 := (show ∀ j ∈ fixedRegs, j ≠ 0 by decide) j hj
      rw [gf,w.regs,setReg,ite_eq_right h0,saved j hj]
    · rw [gf]; rfl

def finalHexMemory (s : X86.State σ) (raw : Bytes) : σ :=
  if raw.length < 4 then s.external
  else hexStores s (raw.length - (hex4 raw).rest.length) (hex4 raw).written

structure HexReturn (s t : X86.State σ) (raw : Bytes) : Prop where
  path : Binary.LocalPath hex4Code s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  mem : t.external = finalHexMemory s raw
  result : dword t 0 = if (codeUnit raw).isSome then 1 else 0

structure TracedHexReturn (s t : X86.State σ) (raw : Bytes) : Prop where
  path : ToolsTrace.Returning t.RIP (Binary.LocalPath hex4Code s t) (LocalPath hex4Code s t)
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  mem : t.external = finalHexMemory s raw
  result : dword t 0 = if (codeUnit raw).isSome then 1 else 0

omit [DataModel σ] [StackModel σ] in
theorem TracedHexReturn.forget {raw : Bytes} (p : TracedHexReturn s t raw) : HexReturn s t raw :=
  ⟨p.path.forget,p.ready,p.rip,p.sp,p.saved,p.mem,p.result⟩

theorem hex4_ret_traced {raw : Bytes} (h : Binary.Site hex4Code s 0xe30) (layout : HexLayout s raw) :
    ∃ t, TracedHexReturn s t raw := by
  by_cases short : raw.length < 4
  · obtain ⟨t,steps,r,mem,zero⟩ := hex4_short_ret_traced h layout.first layout.last
      (by rw [← layout.size] at short; exact short) layout.returnReadable layout.target
    refine ⟨t,steps,r.ready,r.rip,r.rsp,r.saved,?_,?_⟩
    · rw [finalHexMemory,ite_eq_left short]; exact mem
    · rw [← hex4_eq,hex4_short short]; exact zero
  obtain ⟨a,start⟩ := hexStart layout h (Nat.le_of_not_lt short)
  obtain ⟨b,done⟩ := fourDigits layout start (Nat.le_of_not_lt short)
  obtain ⟨c,pc⟩ := hexOutput layout done
  obtain ⟨_,slot,ra,bp,tar⟩ := layout.restore _ done.le _ c pc.mem
  have top : stackTop c = gpr s 5 := by
    change memLoad c.external (stackPtr c) 64 = _
    rw [pc.sp,bp]
  obtain ⟨d,rd,ip,pop⟩ := ToolsTrace.popReg pc.toSite (by rw [pc.sp]; exact slot) 0xee8 5 1
    (pop_r64_effect_step_data 0x100000ee7 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000ee7 0x5d (by decide)) rfl rfl rfl
  have sp : stackPtr d = stackPtr s := by
    rw [pop.rsp,pc.sp,pushAddr]
    exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop s := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,sp,tar]
  have ds : Binary.Site hex4Code d 0xee8 :=
    ⟨rd,ip,h.wide,CodeIn.of_external_eq pop.mem pc.text⟩
  obtain ⟨t,r⟩ := ToolsTrace.ret ds (by rw [sp]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact layout.target) rfl rfl
  have m : Member hex4Code c := by rw [Member,pc.rip]; decide
  have z : Member hex4Code d := by rw [Member,ip]; decide
  have path := pc.path.join (.cons m pop.trace (.nil _))
  refine ⟨t,⟨path.forget.join (.cons z r.step (.nil _)),
    fun zero => path.join (.cons z (r.trace zero) (.nil _))⟩,r.ready,r.rip.trans target,by rw [r.rsp,sp],?_,?_,?_⟩
  · intro j hj
    obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧ (j = 5 ∨ j ∈ fixedRegs) by decide) j hj
    rw [r.keep j (by simpa using notsp)]
    by_cases isbp : j = 5
    · subst j; exact pop.set.trans top
    · rw [pop.keep j (by simp; exact ⟨notsp,isbp⟩),pc.saved j (other.resolve_left isbp)]
  · rw [finalHexMemory,ite_eq_right short,r.mem,pop.mem,pc.mem]
  · rw [dword,r.keep 0 (by decide),pop.keep 0 (by decide),pc.value,← hex4_eq,HexResult.result]
    cases (hex4 raw).written <;> rfl

theorem hex4_ret {raw : Bytes} (h : Binary.Site hex4Code s 0xe30) (layout : HexLayout s raw) :
    ∃ t, HexReturn s t raw := by
  obtain ⟨u,r⟩ := hex4_ret_traced h layout
  exact ⟨u,r.forget⟩

theorem hex4_steps_traced {raw : Bytes} (h : Binary.Site hex4Code s 0xe30) (layout : HexLayout s raw) :
    ∃ t n, Steps s t n ∧ TracedHexReturn s t raw := by
  obtain ⟨t,r⟩ := hex4_ret_traced h layout
  obtain ⟨n,path⟩ := r.path.forget.path
  exact ⟨t,n,path,r⟩

theorem hex4_steps {raw : Bytes} (h : Binary.Site hex4Code s 0xe30) (layout : HexLayout s raw) :
    ∃ t n, Steps s t n ∧ HexReturn s t raw := by
  obtain ⟨u,n,p,r⟩ := hex4_steps_traced h layout
  exact ⟨u,n,p,r.forget⟩

end HexMachine

section UTF8Safety
open JobChannel.Controller.UTF8

private theorem unitsAppend {xs ys : Bytes} (a : Units xs) (b : Units ys) : Units (xs ++ ys) := by
  induction a with
  | nil => exact b
  | ascii lo hi _ ih => exact .ascii lo hi ih
  | more first _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .more first ih

private theorem dropAscii {b : UInt8} {xs : Bytes} (h : Units (b :: xs)) (lo : b.toNat < 128) :
    Units xs := by
  cases h with
  | ascii _ _ tail => exact tail
  | more first => have := first.low; omega

private theorem spaceUnits {xs : Bytes} (valid : Units xs) : Units (space xs) := by
  rw [space_eq,ws]
  induction xs with
  | nil => exact .nil
  | cons b xs ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i white
      exact ih (dropAscii valid ((show ∀ c, whitespace c = true → c.toNat < 128 by decide) b white))
    · exact valid

private theorem hexUnits {xs rest : Bytes} {v : Nat} (valid : Units xs)
    (h : (hex4 xs).result = some (v,rest)) : Units rest := by
  obtain ⟨_,_,a,b,c,d,x,y,z,w,rfl,ha,hb,hc,hd,_⟩ := hex4_spec h
  have small {k : UInt8} {i : Nat} (ok : hexValue k = some i) : k.toNat < 128 := by
    have yes : (hexValue k).isSome = true := by rw [ok]; rfl
    exact (show ∀ r : UInt8, (hexValue r).isSome = true → r.toNat < 128 by decide) k yes
  exact dropAscii (dropAscii (dropAscii (dropAscii valid (small ha)) (small hb)) (small hc)) (small hd)

private theorem scalarUnits {xs rest : Bytes} {v : Nat} (valid : Units xs)
    (h : scalar xs = some (v,rest)) : Units rest := by
  unfold scalar at h
  obtain ⟨⟨x,tail⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
  have vt := hexUnits valid hx
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h
    · obtain ⟨⟨y,last⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
      have vy := hexUnits (dropAscii (dropAscii vt (by decide)) (by decide)) hy
      dsimp only at h
      split at h
      · change some (0x10000 + (x-0xd800)*1024 + (y-0xdc00),last) = some (v,rest) at h
        exact (Prod.mk.inj (Option.some.inj h)).2 ▸ vy
      · contradiction
    · contradiction
  · cases h; exact vt

private theorem escapeUnits {xs chunk rest : Bytes} (valid : Units xs)
    (ok : escape xs = some (chunk,rest)) : Units chunk ∧ Units rest := by
  unfold escape at ok
  split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨.ascii (by decide) (by decide) .nil,dropAscii valid (by decide)⟩)
    | skip
  unfold uEscape at ok
  obtain ⟨⟨v,tail⟩,h,hout⟩ := Option.map_eq_some_iff.mp ok
  cases hout
  obtain ⟨pos,g,_⟩ := scalar_spec h
  refine ⟨units ?_,scalarUnits (dropAscii valid (by decide)) h⟩
  have clean := (encodeScalar_safe pos g).1
  change text (encodeScalar v) = true
  rw [text,Bool.and_eq_true]
  refine ⟨by simp [clean],?_⟩
  rw [encodeScalar_eq g,literal,String.toUTF8_eq_toByteArray,Array.toArray_toList]
  simp [String.fromUTF8?]
  exact ⟨[Char.ofNat v],rfl⟩

private theorem copyHigh {fuel : Nat} {xs rest out v tail : Bytes}
    (high : ∀ b ∈ xs, 128 ≤ b.toNat)
    (ok : (stringLoop fuel (xs ++ rest) out).result = some (v,tail)) :
    ∃ n, n + xs.length = fuel ∧ (stringLoop n rest (out ++ xs)).result = some (v,tail) := by
  induction xs generalizing fuel out with
  | nil => exact ⟨fuel,rfl,by simpa using ok⟩
  | cons b xs ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      have bad : b ≠ 34 ∧ b ≠ 92 ∧ ¬b < 32 :=
        (show ∀ c : UInt8, 128 ≤ c.toNat → c ≠ 34 ∧ c ≠ 92 ∧ ¬c < 32 by decide)
          b (high _ List.mem_cons_self)
      obtain ⟨q,e,lo⟩ := bad
      simp only [List.cons_append,stringLoop,ite_eq_right lo] at ok
      obtain ⟨k,num,run⟩ := ih (fun x hx => high x (List.mem_cons_of_mem _ hx)) ok
      refine ⟨k,by simp only [List.length_cons]; omega,?_⟩
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using run

private theorem stringLoop_units {fuel : Nat} {raw out v tail : Bytes}
    (valid : Units raw) (clean : Units out)
    (ok : (stringLoop fuel raw out).result = some (v,tail)) : Units v ∧ Units tail := by
  induction fuel using Nat.strongRecOn generalizing raw out with
  | ind fuel ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      cases valid with
      | nil => contradiction
      | @ascii b xs lo hi next =>
        by_cases quote : b = 34
        · subst b
          change some (out,space xs) = some (v,tail) at ok
          cases ok
          exact ⟨clean,spaceUnits next⟩
        by_cases backslash : b = 92
        · subst b
          rw [stringLoop] at ok
          cases esc : escape xs with
          | none => rw [esc] at ok; contradiction
          | some p =>
            rcases p with ⟨chunk,rest⟩
            rw [esc] at ok
            obtain ⟨a,b⟩ := escapeUnits next esc
            exact ih n (Nat.lt_succ_self _) b (unitsAppend clean a) ok
        simp only [stringLoop] at ok
        split at ok
        · contradiction
        · exact ih n (Nat.lt_succ_self _) next (unitsAppend clean (.ascii lo hi .nil)) ok
      | @more b y ys rest unit next =>
        have high : ∀ x ∈ b :: y :: ys, 128 ≤ x.toNat := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | later
          · have := unit.low; omega
          · exact (unit.checked x later).1
        obtain ⟨k,num,run⟩ := copyHigh (xs := b :: y :: ys) (rest := rest) high ok
        have chunk : Units (b :: y :: ys) := by
          have a : Units (b :: ((y :: ys) ++ [])) := .more unit .nil
          simpa using a
        exact ih k (by simp only [List.length_cons] at num; omega) next (unitsAppend clean chunk) run

theorem string_utf8 {raw v tail : Bytes} (valid : text raw = true)
    (ok : (string raw).result = some (v,tail)) : text v = true ∧ text tail = true := by
  have before := spaceUnits (units valid)
  rw [string] at ok
  split at ok
  · rename_i xs eq
    rw [eq] at before
    obtain ⟨a,b⟩ := stringLoop_units (dropAscii before (by decide)) .nil ok
    exact ⟨a.text,b.text⟩
  · contradiction

theorem space_utf8 {xs : Bytes} (valid : text xs = true) : text (space xs) = true :=
  (spaceUnits (units valid)).text

theorem tail_utf8 {b : UInt8} {xs : Bytes} (valid : text (b :: xs) = true) (lo : b.toNat < 128) :
    text xs = true := (dropAscii (units valid) lo).text

private def advanceChars : String.Pos.Raw → List Char → String.Pos.Raw
  | p, [] => p
  | p, c :: cs => advanceChars (p + c) cs

private theorem advance_size (p : String.Pos.Raw) (cs : List Char) :
    (advanceChars p cs).byteIdx = p.byteIdx + (String.ofList cs).utf8ByteSize := by
  induction cs generalizing p with
  | nil => simp [advanceChars]
  | cons c cs ih =>
    rw [advanceChars,ih,String.ofList_cons,String.utf8ByteSize_append,
      String.utf8ByteSize_singleton,String.Pos.Raw.byteIdx_add_char,Nat.add_assoc]

private theorem advance_append (p : String.Pos.Raw) (xs ys : List Char) :
    advanceChars p (xs ++ ys) = advanceChars (advanceChars p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons c cs ih => exact ih _

private theorem advance_ne (p : String.Pos.Raw) (c : Char) (cs : List Char) :
    p ≠ advanceChars p (c :: cs) := by
  intro eq
  have h := congrArg String.Pos.Raw.byteIdx eq
  rw [advance_size,String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton] at h
  have := c.utf8Size_pos
  omega

private theorem extractPart (p : String.Pos.Raw) (xs ys : List Char) :
    String.Pos.Raw.extract.go₂ (xs ++ ys) p (advanceChars p xs) = xs := by
  induction xs generalizing p with
  | nil => cases ys <;> simp [String.Pos.Raw.extract.go₂,advanceChars]
  | cons c cs ih =>
    rw [List.cons_append,String.Pos.Raw.extract.go₂,ite_eq_right (advance_ne _ _ _),advanceChars,ih]

private theorem extractFrom (p : String.Pos.Raw) (xs ys : List Char) (e : String.Pos.Raw) :
    String.Pos.Raw.extract.go₁ (xs ++ ys) p (advanceChars p xs) e =
      String.Pos.Raw.extract.go₂ ys (advanceChars p xs) e := by
  induction xs generalizing p with
  | nil => cases ys <;> simp [String.Pos.Raw.extract.go₁,String.Pos.Raw.extract.go₂,advanceChars] <;> rfl
  | cons c cs ih =>
    rw [List.cons_append,String.Pos.Raw.extract.go₁,ite_eq_right (advance_ne _ _ _),advanceChars,ih]

private theorem extractMiddle (xs ys zs : List Char) :
    (advanceChars 0 xs).extract (String.ofList (xs ++ ys ++ zs)) (advanceChars 0 (xs ++ ys)) =
      String.ofList ys := by
  rw [String.Pos.Raw.extract,advance_append,List.append_assoc,String.toList_ofList]
  split
  · rename_i h
    rw [advance_size (advanceChars 0 xs)] at h
    cases ys with
    | nil => rfl
    | cons c cs =>
      rw [String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton] at h
      have := c.utf8Size_pos
      omega
  · rw [extractFrom,extractPart]

private theorem rawGet (xs ys : List Char) (c : Char) (p : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux (xs ++ c :: ys) p (advanceChars p xs) = c := by
  induction xs generalizing p with
  | nil => simp [advanceChars,String.Pos.Raw.utf8GetAux]
  | cons a as ih =>
    rw [List.cons_append,String.Pos.Raw.utf8GetAux,ite_eq_right (advance_ne _ _ _),advanceChars,ih]

private theorem encoded (xs : List Char) :
    literal (String.ofList xs) = xs.flatMap String.utf8EncodeChar := by
  rw [literal,String.toUTF8_eq_toByteArray,String.toByteArray_ofList,List.utf8Encode,
    List.data_toByteArray,List.toList_toArray]

private theorem notSlash (c : Char) (ne : c ≠ '/') : 47 ∉ String.utf8EncodeChar c := by
  have val : c.toNat = c.val.toNat := rfl
  have different : c.val.toNat ≠ 47 := by
    intro eq
    exact ne (Char.ext (UInt32.toNat_inj.mp eq))
  have valid := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at valid
  unfold String.utf8EncodeChar
  dsimp only
  split
  · simp [← UInt8.toNat_inj]; omega
  split
  · simp [← UInt8.toNat_inj]; omega
  split <;> simp [← UInt8.toNat_inj] <;> omega

private theorem slashEnd (p : String.Pos.Raw) :
    (p + '/').unoffsetBy (String.Pos.Raw.next "/" 0) = p := by
  cases p with
  | mk n =>
    change String.Pos.Raw.mk (n + 1 - 1) = _
    rw [Nat.add_sub_cancel]

private theorem splitAuxBytes (pre mid tail : List Char) (acc : List String)
    (clean : 47 ∉ mid.flatMap String.utf8EncodeChar) :
    (String.splitOnAux (String.ofList (pre ++ mid ++ tail)) "/"
        (advanceChars 0 pre) (advanceChars 0 (pre ++ mid)) 0 acc).map literal =
    acc.reverse.map literal ++ ((mid ++ tail).flatMap String.utf8EncodeChar).splitOn 47 := by
  induction tail generalizing pre mid acc with
  | nil =>
    have stop : (advanceChars 0 (pre ++ mid)).atEnd (String.ofList (pre ++ mid ++ [])) = true := by
      rw [List.append_nil,String.Pos.Raw.atEnd,advance_size,decide_eq_true_eq]; omega
    rw [String.splitOnAux,ite_eq_left stop,extractMiddle]
    rw [List.append_nil,List.splitOn_eq_singleton clean,List.reverse_cons,List.map_append,
      List.map_singleton,encoded]
  | cons c cs ih =>
    have more : ¬ (advanceChars 0 (pre ++ mid)).atEnd
        (String.ofList (pre ++ mid ++ c :: cs)) = true := by
      rw [String.Pos.Raw.atEnd,advance_size,decide_eq_true_eq,
        String.ofList_append (l₁ := pre ++ mid),String.utf8ByteSize_append,
        String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton]
      have := c.utf8Size_pos
      simp only [show (0 : String.Pos.Raw).byteIdx = 0 by rfl]
      omega
    have get : (advanceChars 0 (pre ++ mid)).get (String.ofList (pre ++ mid ++ c :: cs)) = c := by
      rw [String.Pos.Raw.get,String.toList_ofList,rawGet]
    rw [String.splitOnAux,ite_eq_right more,get]
    by_cases slash : c = '/'
    · subst c
      rw [ite_eq_left (by decide),ite_eq_left (by decide)]
      simp only [String.Pos.Raw.next,get,show String.Pos.Raw.get "/" 0 = '/' by decide]
      have sub : ((advanceChars 0 (pre ++ mid)) + '/').unoffsetBy ((0 : String.Pos.Raw) + '/') =
          advanceChars 0 (pre ++ mid) := slashEnd _
      rw [sub,extractMiddle]
      have step := ih (pre ++ mid ++ ['/']) [] (String.ofList mid :: acc) (by simp)
      simp only [List.append_nil,List.nil_append,advance_append,advanceChars,List.reverse_cons,
        List.map_append,List.map_singleton,encoded,List.append_assoc,List.cons_append] at step
      rw [List.flatMap_append,List.flatMap_cons,show String.utf8EncodeChar '/' = [47] by rfl,
        List.cons_append,List.nil_append,List.splitOn_append_cons_self_of_not_mem clean]
      simpa only [advance_append,List.append_assoc,List.cons_append,List.nil_append] using step
    · have neq : ¬(c == String.Pos.Raw.get "/" 0) = true := by
        rw [beq_iff_eq]; exact slash
      rw [ite_eq_right neq]
      have zero : (advanceChars 0 (pre ++ mid)).unoffsetBy 0 = advanceChars 0 (pre ++ mid) := by
        cases advanceChars 0 (pre ++ mid); rfl
      rw [zero,String.Pos.Raw.next,get]
      have step := ih pre (mid ++ [c]) acc (by
        simp only [List.flatMap_append,List.flatMap_singleton,List.mem_append,not_or]
        exact ⟨clean,notSlash c slash⟩)
      simpa only [advance_append,advanceChars,List.append_assoc,List.cons_append,List.nil_append] using step

theorem split_slash (s : String) : (s.splitOn "/").map literal = (literal s).splitOn 47 := by
  rw [String.splitOn,ite_eq_right (by decide)]
  have step := splitAuxBytes [] [] s.toList [] (by simp)
  have data := encoded s.toList
  rw [String.ofList_toList] at data
  simpa only [List.nil_append,List.reverse_nil,List.map_nil,advanceChars,String.ofList_toList,← data] using step

private theorem readLiteral {xs : Bytes} {s : String}
    (h : String.fromUTF8? ⟨xs.toArray⟩ = some s) : literal s = xs := by
  unfold String.fromUTF8? at h
  split at h
  · cases h
    simp [literal]
  · contradiction

private theorem literal_inj {s t : String} : literal s = literal t ↔ s = t := by
  refine ⟨fun h => String.toByteArray_inj.mp ?_,fun h => h ▸ rfl⟩
  have eq := congrArg (fun x => ByteArray.mk x.toArray) h
  simp only [literal,String.toUTF8_eq_toByteArray,Array.toArray_toList] at eq
  exact eq

private theorem slash_start (s : String) : s.startsWith "/" = ((literal s).head? == some 47) := by
  apply Bool.eq_iff_iff.mpr
  rw [String.startsWith_string_iff,beq_iff_eq]
  have data := encoded s.toList
  rw [String.ofList_toList] at data
  rw [data,show "/".toList = ['/'] by rfl]
  cases s.toList with
  | nil => simp
  | cons c cs =>
    rw [List.flatMap_cons]
    by_cases yes : c = '/'
    · subst c; simp [show String.utf8EncodeChar '/' = [47] by rfl]
    have nonempty : String.utf8EncodeChar c ≠ [] := by
      unfold String.utf8EncodeChar
      dsimp only
      split
      · simp
      split
      · simp
      split <;> simp
    have ne := notSlash c yes
    cases e : String.utf8EncodeChar c with
    | nil => contradiction
    | cons b bs =>
      rw [e] at ne
      simp only [List.mem_cons,not_or] at ne
      simp [Ne.symm yes,Ne.symm ne.1]

private def weight : List Bytes → Nat
  | [] => 0
  | x :: xs => 1 + x.length + weight xs

private theorem splitFacts (raw : Bytes) (nz : 0 ∉ raw) :
    weight (raw.splitOn 47) = raw.length + 1 ∧ ∀ x ∈ raw.splitOn 47, 47 ∉ x ∧ 0 ∉ x := by
  induction raw with
  | nil => simp [weight,List.splitOn_nil]
  | cons b xs ih =>
    simp only [List.mem_cons,not_or] at nz
    obtain ⟨nb,nt⟩ := nz
    obtain ⟨count,clean⟩ := ih nt
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · simp only [weight,List.length_cons,List.length_nil,count,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro x (rfl|hx)
      · simp
      · exact clean x hx
    · rename_i diff
      have ne : (47 : UInt8) ≠ b := fun eq => diff (beq_iff_eq.mpr eq.symm)
      cases e : xs.splitOn 47 with
      | nil => exact (List.splitOn_ne_nil 47 xs e).elim
      | cons c cs =>
        rw [e,weight] at count
        rw [e] at clean
        simp only [List.modifyHead_cons,weight,List.length_cons,List.mem_cons]
        refine ⟨by omega,?_⟩
        rintro x (rfl|hx)
        · obtain ⟨a,d⟩ := clean c List.mem_cons_self
          simp only [List.mem_cons,not_or]
          exact ⟨⟨ne,a⟩,⟨nb,d⟩⟩
        · exact clean x (List.mem_cons_of_mem c hx)

def trimParent (buf : Bytes) : Bytes :=
  (buf.reverse.dropWhile (· != 47)).tail.reverse

def appendPart (buf part : Bytes) : Option Bytes :=
  if part = [] ∨ part = [46] then some buf
  else if part = [46,46] then
    if buf.length ≤ 5 then none else some (trimParent buf)
  else if 60 < part.length ∨ 262 ≤ buf.length + 1 + part.length then none
  else if buf = [] ∧ part ≠ [119,111,114,107] then none
  else some (buf ++ 47 :: part)

def pathBytes (allowRoot : Bool) (input : Bytes) : Option Bytes := do
  if input.isEmpty || input.length ≥ 256 then none else
  let initial := if input.head? == some 47 then [] else [47,119,111,114,107]
  let result ← (input.splitOn 47).foldlM appendPart initial
  if result.isEmpty || (result.length == 5 && !allowRoot) || result.length ≥ 256 then none
  else return result ++ [0]

private def render : Place → Bytes
  | .absolute => []
  | .work ps => (Path.mk ps.reverse).bytes

private theorem render_push (ps : List Bytes) (x : Bytes) :
    render (.work (x :: ps)) = render (.work ps) ++ 47 :: x := by
  simp [render,Path.bytes,List.flatMap_append]

private theorem render_positive (ps : List Bytes) : 5 ≤ (render (.work ps)).length := by
  rw [render,Path.bytes,List.length_append,show (literal "/work").length = 5 by rfl]
  omega

theorem trimParent_eq {x : Bytes} (buf : Bytes) (ok : 47 ∉ x) :
    trimParent (buf ++ 47 :: x) = buf := by
  have clean : ∀ v ∈ x.reverse, (v != (47 : UInt8)) = true := by
    intro v mem
    rw [bne_iff_ne]
    intro eq
    subst v
    exact ok (List.mem_reverse.mp mem)
  rw [trimParent,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.dropWhile_append_of_pos clean,List.cons_append,List.nil_append,
    List.dropWhile_cons_of_neg (by decide),List.tail_cons,List.reverse_reverse]

private theorem literal_clean {x : String} (nz : 0 ∉ literal x) : text (literal x) = true := by
  simp [text,literal,String.fromUTF8?]
  exact ⟨by simpa [literal] using nz,x.isValidUTF8⟩

private theorem part_eq {x : String} (sep : 47 ∉ literal x) (nz : 0 ∉ literal x)
    (empty : x ≠ "") (dot : x ≠ ".") (parent : x ≠ "..") :
    partOK (literal x) = true ↔ (literal x).length ≤ 60 := by
  have ne : literal x ≠ [] := mt (literal_inj (s := x) (t := "")).mp empty
  simp [partOK,ne,literal_clean nz,sep,literal_inj,dot,parent]

private theorem partSimulation {x : String} {stack : Place}
    (sep : 47 ∉ literal x) (nz : 0 ∉ literal x) (well : wellFormed stack)
    (bound : (render stack).length + 1 + (literal x).length < 262) :
    appendPart (render stack) (literal x) = (pathStep stack x).map render := by
  have e : literal x = [] ↔ x = "" := literal_inj (t := "")
  have d : literal x = [46] ↔ x = "." := literal_inj (t := ".")
  have p : literal x = [46,46] ↔ x = ".." := literal_inj (t := "..")
  have w : literal x = [119,111,114,107] ↔ x = "work" := literal_inj (t := "work")
  rw [appendPart,pathStep.eq_def]
  by_cases empty : x = ""
  · subst x; rfl
  by_cases dot : x = "."
  · subst x; rfl
  have notIgnored : ¬(x.isEmpty || x == ".") = true := by simp [empty,dot]
  rw [ite_eq_right (by rw [e,d]; exact not_or.mpr ⟨empty,dot⟩),ite_eq_right notIgnored]
  by_cases up : x = ".."
  · rw [ite_eq_left (p.mpr up),ite_eq_left up]
    cases stack with
    | absolute => rfl
    | work ps =>
      cases ps with
      | nil => rfl
      | cons y ys =>
        have sepY : 47 ∉ y := by
          have good : partOK y = true := List.all_eq_true.mp well y List.mem_cons_self
          simp [partOK] at good
          exact good.1.1.2
        have used := render_positive ys
        rw [render_push,List.length_append,List.length_cons,ite_eq_right (by omega),trimParent_eq _ sepY]
        rfl
  rw [ite_eq_right (mt p.mp up),ite_eq_right up]
  have fits := part_eq sep nz empty dot up
  cases stack with
  | absolute =>
    by_cases first : x = "work"
    · subst x; rfl
    simp only [render,first,ite_false,Option.map_none]
    split
    · rfl
    · rw [ite_eq_left ⟨trivial,mt w.mp first⟩]
  | work ps =>
    have pos := render_positive ps
    have ne : render (.work ps) ≠ [] := by intro eq; rw [eq] at pos; contradiction
    by_cases size : (literal x).length ≤ 60
    · rw [ite_eq_right (by omega),ite_eq_right (fun bad => ne bad.1)]
      simp only [fits.mpr size,ite_true,Option.map_some,render_push]
    · rw [ite_eq_left (.inl (by omega))]
      simp only [ite_eq_right (mt fits.mp size),Option.map_none]

theorem appendPart_bound {buf part next : Bytes} (ok : appendPart buf part = some next) :
    next.length ≤ buf.length + 1 + part.length := by
  have le : (trimParent buf).length ≤ buf.length := by
    rw [trimParent,List.length_reverse,List.length_tail]
    have h := (List.dropWhile_sublist (l := buf.reverse) (· != 47)).length_le
    rw [List.length_reverse] at h
    omega
  unfold appendPart at ok
  split at ok
  · cases ok; omega
  split at ok
  · split at ok
    · contradiction
    · cases ok; omega
  split at ok
  · contradiction
  split at ok
  · contradiction
  · cases ok; simp only [List.length_append,List.length_cons]; omega

private theorem foldSimulation (parts : List String) (stack : Place) (good : wellFormed stack)
    (clean : ∀ x ∈ parts.map literal, 47 ∉ x ∧ 0 ∉ x)
    (fits : (render stack).length + weight (parts.map literal) < 262) :
    (parts.map literal).foldlM appendPart (render stack) =
      (parts.foldlM pathStep stack).map render := by
  induction parts generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons] at fits clean ⊢
    rw [weight] at fits
    obtain ⟨sep,nz⟩ := clean _ List.mem_cons_self
    have eq := partSimulation sep nz good (by omega)
    rw [List.foldlM_cons,List.foldlM_cons,eq]
    cases step : pathStep stack x with
    | none => rfl
    | some q =>
      rw [step,Option.map_some] at eq
      have le := appendPart_bound eq
      exact ih q (pathStep_preserves good step) (fun p h => clean p (List.mem_cons_of_mem _ h))
        (by omega)

theorem pathBytes_eq {input : Bytes} (valid : text input = true) (allowRoot : Bool) :
    pathBytes allowRoot input = (path allowRoot input).map (fun p => p.bytes ++ [0]) := by
  have nz := (units valid).encode.1
  simp only [text,Bool.and_eq_true] at valid
  obtain ⟨s,read⟩ := Option.isSome_iff_exists.mp valid.2
  have data := readLiteral read
  rw [pathBytes,path,normalize]
  have guards : (input.isEmpty || decide (input.length ≥ 256)) =
      (input.isEmpty || decide (input.length > 255) || input.contains 0) := by simp [nz]; rfl
  rw [← guards]
  split
  · rfl
  rename_i allowed
  have length : input.length ≤ 255 := by simp at allowed; omega
  obtain ⟨size,clean⟩ := splitFacts input nz
  have splitAt : (s.splitOn "/").map literal = input.splitOn 47 := by rw [split_slash,data]
  let start : Place := if s.startsWith "/" then .absolute else .work []
  have init : wellFormed start := by unfold start; split <;> trivial
  have small : (render start).length ≤ 5 := by unfold start; split <;> decide
  have beginAt : (if input.head? == some 47 then [] else [47,119,111,114,107]) = render start := by
    unfold start
    rw [slash_start,data]
    split <;> rfl
  have sim := foldSimulation (s.splitOn "/") start init (by rw [splitAt]; exact clean)
    (by rw [splitAt,size]; omega)
  rw [splitAt] at sim
  rw [beginAt,read]
  dsimp only
  rw [sim]
  simp only [bind,Option.bind_some]
  change (do
    let result ← ((s.splitOn "/").foldlM pathStep start).map render
    if result.isEmpty || (result.length == 5 && !allowRoot) || result.length ≥ 256 then none
    else return result ++ [0]) = _
  cases run : (s.splitOn "/").foldlM pathStep start with
  | none => rfl
  | some place =>
    cases place with
    | absolute => rfl
    | work ps =>
      have pos := render_positive ps
      have nonempty : (render (.work ps)).isEmpty = false := by
        cases e : render (.work ps) with
        | nil => rw [e] at pos; contradiction
        | cons => rfl
      simp only [Option.map_some,bind,Option.bind_some,nonempty,Bool.false_or]
      rw [Bool.or_comm]
      simp only [render,pure,Option.bind_some]
      let p := Path.mk ps.reverse
      let bad := decide (p.bytes.length ≥ 256) || (p.bytes.length == 5 && !allowRoot)
      change (if bad then none else some (p.bytes ++ [0])) =
        (if bad then none else some p).map (fun x => x.bytes ++ [0])
      split <;> rfl

theorem pathBytes_work_confined {input dest : Bytes} {allowRoot : Bool}
    (valid : text input = true) (ok : pathBytes allowRoot input = some dest) :
    Canonical allowRoot dest := by
  rw [pathBytes_eq valid] at ok
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact path_work_confined h

end UTF8Safety

section Frames
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem xa31 (h : Cursor stringCode origin s 0xa31) :
    ∃ t, Cursor stringCode origin t 0xa34 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa34
    (mov_r64_r64_effect_step 0x100000a31 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000a31 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xa3d (h : Cursor stringCode origin s 0xa3d) :
    ∃ t, Cursor stringCode origin t 0xa41 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 - 0x28) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa41
    (sub_r64_imm8_effect_step 0x100000a3d 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    (sub_r64_imm8_effect_exact 0x100000a3d 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

private theorem xa41 [DataModel σ] (h : Cursor stringCode origin s 0xa41) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, Cursor stringCode origin t 0xa44 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa44
    (mov_r64_m64_effect_step_data 0x100000a41 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000a41 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xa44 [DataModel σ] (h : Cursor stringCode origin s 0xa44) (rd : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, Cursor stringCode origin t 0xa48 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa48
    (mov_r64_m64_effect_step_data 0x100000a44 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000a44 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xa48 (h : Cursor stringCode origin s 0xa48) :
    ∃ t, Cursor stringCode origin t 0xa4b ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 1).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa4b
    (cmp_r64_r64_effect_step 0x100000a48 0x48 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000a48 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem xa4b [DataModel σ] (h : Cursor stringCode origin s 0xa4b) :
    ∃ t, Cursor stringCode origin t (if cond s 3 then 0xa76 else 0xa4d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0xa76 else 0xa4d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a4b) (jcc_rel8_effect_step 0x100000a4b 3 0x29) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a4b) (jcc_rel8_effect_exact 0x100000a4b 3 0x29) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0xa76 else pcAt 0xa4d) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa76 [DataModel σ] (h : Cursor stringCode origin s 0xa76) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, Cursor stringCode origin t 0xa79 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa79
    (mov_r64_m64_effect_step_data 0x100000a76 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000a76 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xa79 (h : Cursor stringCode origin s 0xa79) :
    ∃ t, Cursor stringCode origin t 0xa7c ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 1 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa7c
    (cmp_r64_r64_effect_step 0x100000a79 0x48 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000a79 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xa7c [DataModel σ] (h : Cursor stringCode origin s 0xa7c) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xe1c else 0xa82) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xe1c else 0xa82)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a7c) (jcc_rel32_effect_step 0x100000a7c 4 0x39a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a7c) (jcc_rel32_effect_exact 0x100000a7c 4 0x39a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xe1c else pcAt 0xa82) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xe1c (h : Cursor stringCode origin s 0xe1c) :
    ∃ t, Cursor stringCode origin t 0xe1e ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe1e
    (xor_r32_r32_effect_step 0x100000e1c 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000e1c 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xe1e (h : Cursor stringCode origin s 0xe1e) :
    ∃ t, Cursor stringCode origin t 0xe22 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x28) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe22
    (add_r64_imm8_effect_step 0x100000e1e 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000e1e 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

private theorem xa4d (h : Cursor stringCode origin s 0xa4d) :
    ∃ t, Cursor stringCode origin t 0xa54 ∧
      gpr t = setReg (gpr s) 2 (0x100003320) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa54
    (lea_r64_effect_step 0x100000a4d 0x48 (by decide) 2 (.rip 0x28cc) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000a4d 0x48 (by decide) 2 (.rip 0x28cc) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xa54 (h : Cursor stringCode origin s 0xa54) :
    ∃ t, Cursor stringCode origin t 0xa60 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa60
    (nop_m_effect_step 0x100000a54 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000a54 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa60 [DataModel σ] (h : Cursor stringCode origin s 0xa60) (rd : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xa64 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 1 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa64
    (movzx_r32_m8_rex_effect_step_data 0x100000a60 0x44 (by decide) 0 (.base 1 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000a60 0x44 (by decide) 0 (.base 1 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xa64 [DataModel σ] (h : Cursor stringCode origin s 0xa64) (rd : DataReadable s (gpr s 8 + (gpr s 2 <<< (0 : Nat)) + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xa69 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 8 + (gpr s 2 <<< (0 : Nat)) + 0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa69
    (cmp_m8_imm8_rex_effect_step_data 0x100000a64 0x41 (by decide) (.sib 8 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000a64 0x41 (by decide) (.sib 8 (some 2) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 8 + (gpr s 2 <<< (0 : Nat)) + 0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xa69 [DataModel σ] (h : Cursor stringCode origin s 0xa69) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xa76 else 0xa6b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xa76 else 0xa6b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a69) (jcc_rel8_effect_step 0x100000a69 4 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a69) (jcc_rel8_effect_exact 0x100000a69 4 0xb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xa76 else pcAt 0xa6b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa6b (h : Cursor stringCode origin s 0xa6b) :
    ∃ t, Cursor stringCode origin t 0xa6e ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa6e
    (inc_r64_effect_step 0x100000a6b 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000a6b 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xa6e [DataModel σ] (h : Binary.Site stringCode s 0xa6e)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xa71 (gpr s 7 + 0) (gpr s 1) := by
  refine ToolsTrace.putBlock (n := 64) h 0xa71 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x100000a6e 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000a6e 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xa71 (h : Cursor stringCode origin s 0xa71) :
    ∃ t, Cursor stringCode origin t 0xa74 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa74
    (cmp_r64_r64_effect_step 0x100000a71 0x48 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000a71 0x48 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xa74 [DataModel σ] (h : Cursor stringCode origin s 0xa74) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xa60 else 0xa76) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xa60 else 0xa76)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a74) (jcc_rel8_effect_step 0x100000a74 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a74) (jcc_rel8_effect_exact 0x100000a74 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa60 else pcAt 0xa76) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa82 [DataModel σ] (h : Cursor stringCode origin s 0xa82) (rd : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xa85 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 1 + 0) 8 == 34) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa85
    (cmp_m8_imm8_effect_step_data 0x100000a82 (.base 1 .none) (by decide) (by decide) (by decide) 0x22)
    (cmp_m8_imm8_effect_exact_data 0x100000a82 (.base 1 .none) (by decide) (by decide) (by decide) 0x22)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 1 + 0) 8) 34 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xa85 [DataModel σ] (h : Cursor stringCode origin s 0xa85) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xe1c else 0xa8b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xe1c else 0xa8b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000a85) (jcc_rel32_effect_step 0x100000a85 5 0x391) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000a85) (jcc_rel32_effect_exact 0x100000a85 5 0x391) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xe1c else pcAt 0xa8b) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa8b (h : Cursor stringCode origin s 0xa8b) :
    ∃ t, Cursor stringCode origin t 0xa8e ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa8e
    (inc_r64_effect_step 0x100000a8b 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000a8b 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xa8e [DataModel σ] (h : Binary.Site stringCode s 0xa8e)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xa91 (gpr s 7 + 0) (gpr s 1) := by
  refine ToolsTrace.putBlock (n := 64) h 0xa91 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x100000a8e 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000a8e 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xa91 (h : Cursor stringCode origin s 0xa91) :
    ∃ t, Cursor stringCode origin t 0xa98 ∧
      gpr t = setReg (gpr s) 14 (0x100003320) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa98
    (lea_r64_effect_step 0x100000a91 0x4c (by decide) 6 (.rip 0x2888) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000a91 0x4c (by decide) 6 (.rip 0x2888) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem xa98 (h : Cursor stringCode origin s 0xa98) :
    ∃ t, Cursor stringCode origin t 0xaa2 ∧
      gpr t = setReg (gpr s) 15 (0x400000000002001) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xaa2
    (mov_r64_imm64_effect_step 0x100000a98 0x49 0xbf (by decide) (by decide) 0x400000000002001)
    (mov_r64_imm64_effect_exact 0x100000a98 0x49 0xbf (by decide) (by decide) 0x400000000002001)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem xaa2 (h : Cursor stringCode origin s 0xaa2) :
    ∃ t, Cursor stringCode origin t 0xaa6 ∧
      gpr t = setReg (gpr s) 10 (gpr s 5 + (-44#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xaa6
    (lea_r64_effect_step 0x100000aa2 0x4c (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000aa2 0x4c (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xaa6 (h : Cursor stringCode origin s 0xaa6) :
    ∃ t, Cursor stringCode origin t 0xaac ∧
      gpr t = setReg (gpr s) 11 (0xe0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xaac
    (mov_r32_imm32_rex_effect_step 0x100000aa6 0x41 0xbb (by decide) (by decide) 0xe0)
    (mov_r32_imm32_rex_effect_exact 0x100000aa6 0x41 0xbb (by decide) (by decide) 0xe0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem xaac [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xaac) :
    ∃ t, Cursor stringCode origin t 0xaba ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xaba
    (jmp_rel8_effect_step_data 0x100000aac 0xc (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000aac 0xc (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xab0 (h : Cursor stringCode origin s 0xab0) :
    ∃ t, Cursor stringCode origin t 0xab2 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xab2
    (xor_r32_r32_effect_step 0x100000ab0 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000ab0 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xab2 (h : Cursor stringCode origin s 0xab2) :
    ∃ t, Cursor stringCode origin t 0xab4 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 3 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xab4
    (test_r8_r8_effect_step 0x100000ab2 0xdb (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000ab2 0xdb (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 3 &&& octet s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem xab4 [DataModel σ] (h : Cursor stringCode origin s 0xab4) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xe1e else 0xaba) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xe1e else 0xaba)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ab4) (jcc_rel32_effect_step 0x100000ab4 5 0x364) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ab4) (jcc_rel32_effect_exact 0x100000ab4 5 0x364) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xe1e else pcAt 0xaba) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xaba [DataModel σ] (h : Cursor stringCode origin s 0xaba) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, Cursor stringCode origin t 0xabd ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xabd
    (mov_r64_m64_effect_step_data 0x100000aba 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000aba 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xabd [DataModel σ] (h : Cursor stringCode origin s 0xabd) (rd : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, Cursor stringCode origin t 0xac1 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xac1
    (mov_r64_m64_effect_step_data 0x100000abd 0x48 (by decide) 1 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000abd 0x48 (by decide) 1 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xac1 (h : Cursor stringCode origin s 0xac1) :
    ∃ t, Cursor stringCode origin t 0xac4 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 2).toNat < (gpr s 1).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xac4
    (cmp_r64_r64_effect_step 0x100000ac1 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000ac1 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem xac4 [DataModel σ] (h : Cursor stringCode origin s 0xac4) :
    ∃ t, Cursor stringCode origin t (if cond s 3 then 0xe1c else 0xaca) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0xe1c else 0xaca)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ac4) (jcc_rel32_effect_step 0x100000ac4 3 0x352) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ac4) (jcc_rel32_effect_exact 0x100000ac4 3 0x352) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0xe1c else pcAt 0xaca) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xaca (h : Cursor stringCode origin s 0xaca) :
    ∃ t, Cursor stringCode origin t 0xace ∧
      gpr t = setReg (gpr s) 8 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xace
    (lea_r64_effect_step 0x100000aca 0x4c (by decide) 0 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000aca 0x4c (by decide) 0 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xace [DataModel σ] (h : Binary.Site stringCode s 0xace)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xad1 (gpr s 7 + 0) (gpr s 8) := by
  refine ToolsTrace.putBlock (n := 64) h 0xad1 w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100000ace 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000ace 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xad1 [DataModel σ] (h : Cursor stringCode origin s 0xad1) (rd : DataReadable s (gpr s 2 + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xad5 ∧
      gpr t = setReg (gpr s) 9 ((memLoad s.external (gpr s 2 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xad5
    (movzx_r32_m8_rex_effect_step_data 0x100000ad1 0x44 (by decide) 1 (.base 2 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000ad1 0x44 (by decide) 1 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem xad5 (h : Cursor stringCode origin s 0xad5) :
    ∃ t, Cursor stringCode origin t 0xad9 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 9 == 34) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xad9
    (cmp_r8_imm8_rex_effect_step 0x100000ad5 0x41 0xf9 0x22 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000ad5 0x41 0xf9 0x22 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 34 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xad9 [DataModel σ] (h : Cursor stringCode origin s 0xad9) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xb20 else 0xadb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xb20 else 0xadb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ad9) (jcc_rel8_effect_step 0x100000ad9 5 0x45) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ad9) (jcc_rel8_effect_exact 0x100000ad9 5 0x45) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xb20 else pcAt 0xadb) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xadb [DataModel σ] (h : Binary.Site stringCode s 0xadb)
    (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, PutBlock s t 0xade (gpr s 6 + 0) (0#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0xade w (0#8)
    (mov_m8_imm8_effect_step_data 0x100000adb (.base 6 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x100000adb (.base 6 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

private theorem xade [DataModel σ] (h : Cursor stringCode origin s 0xade) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, Cursor stringCode origin t 0xae1 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xae1
    (mov_r64_m64_effect_step_data 0x100000ade 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000ade 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xae1 [DataModel σ] (h : Cursor stringCode origin s 0xae1) (rd : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, Cursor stringCode origin t 0xae5 ∧
      gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xae5
    (mov_r64_m64_effect_step_data 0x100000ae1 0x48 (by decide) 2 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000ae1 0x48 (by decide) 2 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xae5 (h : Cursor stringCode origin s 0xae5) :
    ∃ t, Cursor stringCode origin t 0xae7 ∧
      gpr t = setReg (gpr s) 3 (mergeGPR 8 1 (gpr s 3)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xae7
    (mov_r8_imm8_effect_step 0x100000ae5 0xb3 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x100000ae5 0xb3 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem xae7 (h : Cursor stringCode origin s 0xae7) :
    ∃ t, Cursor stringCode origin t 0xaec ∧
      gpr t = setReg (gpr s) 0 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xaec
    (mov_r32_imm32_effect_step 0x100000ae7 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000ae7 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xaec (h : Cursor stringCode origin s 0xaec) :
    ∃ t, Cursor stringCode origin t 0xaef ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 1).toNat < (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xaef
    (cmp_r64_r64_effect_step 0x100000aec 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000aec 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem xaef [DataModel σ] (h : Cursor stringCode origin s 0xaef) :
    ∃ t, Cursor stringCode origin t (if cond s 3 then 0xab2 else 0xaf1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0xab2 else 0xaf1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000aef) (jcc_rel8_effect_step 0x100000aef 3 0xc1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000aef) (jcc_rel8_effect_exact 0x100000aef 3 0xc1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0xab2 else pcAt 0xaf1) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xaf1 (h : Cursor stringCode origin s 0xaf1) :
    ∃ t, Cursor stringCode origin t 0xb00 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb00
    (nop_m_effect_step 0x100000af1 [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000af1 [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb00 [DataModel σ] (h : Cursor stringCode origin s 0xb00) (rd : DataReadable s (gpr s 1 + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xb04 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 1 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb04
    (movzx_r32_m8_rex_effect_step_data 0x100000b00 0x44 (by decide) 0 (.base 1 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000b00 0x44 (by decide) 0 (.base 1 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xb04 [DataModel σ] (h : Cursor stringCode origin s 0xb04) (rd : DataReadable s (gpr s 8 + (gpr s 14 <<< (0 : Nat)) + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xb09 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (gpr s 8 + (gpr s 14 <<< (0 : Nat)) + 0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb09
    (cmp_m8_imm8_rex_effect_step_data 0x100000b04 0x43 (by decide) (.sib 8 (some 14) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000b04 0x43 (by decide) (.sib 8 (some 14) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 8 + (gpr s 14 <<< (0 : Nat)) + 0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xb09 [DataModel σ] (h : Cursor stringCode origin s 0xb09) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab2 else 0xb0b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab2 else 0xb0b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b09) (jcc_rel8_effect_step 0x100000b09 4 0xa7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b09) (jcc_rel8_effect_exact 0x100000b09 4 0xa7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab2 else pcAt 0xb0b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb0b (h : Cursor stringCode origin s 0xb0b) :
    ∃ t, Cursor stringCode origin t 0xb0e ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb0e
    (inc_r64_effect_step 0x100000b0b 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000b0b 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xb0e [DataModel σ] (h : Binary.Site stringCode s 0xb0e)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xb11 (gpr s 7 + 0) (gpr s 1) := by
  refine ToolsTrace.putBlock (n := 64) h 0xb11 w (gpr s 1)
    (mov_m64_r64_effect_step_data 0x100000b0e 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000b0e 0x48 (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xb11 (h : Cursor stringCode origin s 0xb11) :
    ∃ t, Cursor stringCode origin t 0xb14 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb14
    (cmp_r64_r64_effect_step 0x100000b11 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000b11 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xb14 [DataModel σ] (h : Cursor stringCode origin s 0xb14) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xb00 else 0xb16) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xb00 else 0xb16)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b14) (jcc_rel8_effect_step 0x100000b14 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b14) (jcc_rel8_effect_exact 0x100000b14 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xb00 else pcAt 0xb16) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb16 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xb16) :
    ∃ t, Cursor stringCode origin t 0xab2 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xab2
    (jmp_rel8_effect_step_data 0x100000b16 0x9a (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000b16 0x9a (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb20 (h : Cursor stringCode origin s 0xb20) :
    ∃ t, Cursor stringCode origin t 0xb22 ∧
      gpr t = setReg (gpr s) 3 (mergeGPR 8 1 (gpr s 3)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb22
    (mov_r8_imm8_effect_step 0x100000b20 0xb3 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x100000b20 0xb3 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem xb22 (h : Cursor stringCode origin s 0xb22) :
    ∃ t, Cursor stringCode origin t 0xb26 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 9).toNat < 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb26
    (cmp_r8_imm8_rex_effect_step 0x100000b22 0x41 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000b22 0x41 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 32 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xb26 [DataModel σ] (h : Cursor stringCode origin s 0xb26) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xab0 else 0xb28) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xab0 else 0xb28)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b26) (jcc_rel8_effect_step 0x100000b26 2 0x88) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b26) (jcc_rel8_effect_exact 0x100000b26 2 0x88) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xab0 else pcAt 0xb28) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb28 (h : Cursor stringCode origin s 0xb28) :
    ∃ t, Cursor stringCode origin t 0xb2c ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 9 == 92) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb2c
    (cmp_r8_imm8_rex_effect_step 0x100000b28 0x41 0xf9 0x5c (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000b28 0x41 0xf9 0x5c (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 9) 92 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xb2c [DataModel σ] (h : Cursor stringCode origin s 0xb2c) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xb78 else 0xb2e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xb78 else 0xb2e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b2c) (jcc_rel8_effect_step 0x100000b2c 5 0x4a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b2c) (jcc_rel8_effect_exact 0x100000b2c 5 0x4a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xb78 else pcAt 0xb2e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb78 [DataModel σ] (h : Binary.Site stringCode s 0xb78)
    (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, PutBlock s t 0xb7b (gpr s 6 + 0) (octet s 9) := by
  refine ToolsTrace.putBlock (n := 8) h 0xb7b w (octet s 9)
    (mov_m8_r8_rex_effect_step_data 0x100000b78 0x44 (by decide) 1 (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000b78 0x44 (by decide) 1 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xb7b [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xb7b) :
    ∃ t, Cursor stringCode origin t 0xbcf ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcf
    (jmp_rel8_effect_step_data 0x100000b7b 0x52 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000b7b 0x52 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbcf (h : Cursor stringCode origin s 0xbcf) :
    ∃ t, Cursor stringCode origin t 0xbd2 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbd2
    (inc_r64_effect_step 0x100000bcf 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000bcf 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem xbd2 (h : Cursor stringCode origin s 0xbd2) :
    ∃ t, Cursor stringCode origin t 0xbd4 ∧
      gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbd4
    (xor_r32_r32_effect_step 0x100000bd2 0xdb (by decide))
    (xor_r32_r32_effect_exact 0x100000bd2 0xdb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem xbd4 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xbd4) :
    ∃ t, Cursor stringCode origin t 0xab2 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xab2
    (jmp_rel32_effect_step_data 0x100000bd4 0xfffffed9 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000bd4 0xfffffed9 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb2e (h : Cursor stringCode origin s 0xb2e) :
    ∃ t, Cursor stringCode origin t 0xb31 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 8 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb31
    (cmp_r64_r64_effect_step 0x100000b2e 0x49 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000b2e 0x49 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xb31 [DataModel σ] (h : Cursor stringCode origin s 0xb31) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab0 else 0xb37) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab0 else 0xb37)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b31) (jcc_rel32_effect_step 0x100000b31 4 0xffffff79) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b31) (jcc_rel32_effect_exact 0x100000b31 4 0xffffff79) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab0 else pcAt 0xb37) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb37 (h : Cursor stringCode origin s 0xb37) :
    ∃ t, Cursor stringCode origin t 0xb3b ∧
      gpr t = setReg (gpr s) 8 (gpr s 2 + 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb3b
    (lea_r64_effect_step 0x100000b37 0x4c (by decide) 0 (.base 2 (.d8 0x2)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000b37 0x4c (by decide) 0 (.base 2 (.d8 0x2)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xb3b [DataModel σ] (h : Binary.Site stringCode s 0xb3b)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xb3e (gpr s 7 + 0) (gpr s 8) := by
  refine ToolsTrace.putBlock (n := 64) h 0xb3e w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100000b3b 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000b3b 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xb3e [DataModel σ] (h : Cursor stringCode origin s 0xb3e) (rd : DataReadable s (gpr s 2 + 1) 1) :
    ∃ t, Cursor stringCode origin t 0xb43 ∧
      gpr t = setReg (gpr s) 13 ((memLoad s.external (gpr s 2 + 1) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb43
    (movzx_r32_m8_rex_effect_step_data 0x100000b3e 0x44 (by decide) 5 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000b3e 0x44 (by decide) 5 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xb43 (h : Cursor stringCode origin s 0xb43) :
    ∃ t, Cursor stringCode origin t 0xb47 ∧
      gpr t = gpr s ∧
      cond t 14 = condHolds 14 (cmpSpec (dword s 13) 101) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb47
    (cmp_r32_imm8_rex_effect_step 0x100000b43 0x41 0xfd 0x65 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b43 0x41 0xfd 0x65 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 101 := sameFlags e.flags
    rw [CoreTransfer.cond,f]

private theorem xb47 [DataModel σ] (h : Cursor stringCode origin s 0xb47) :
    ∃ t, Cursor stringCode origin t (if cond s 14 then 0xb7d else 0xb49) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 14 then 0xb7d else 0xb49)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b47) (jcc_rel8_effect_step 0x100000b47 14 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b47) (jcc_rel8_effect_exact 0x100000b47 14 0x34) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0xb7d else pcAt 0xb49) = _; cases cond s 14 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb49 (h : Cursor stringCode origin s 0xb49) :
    ∃ t, Cursor stringCode origin t 0xb4d ∧
      gpr t = gpr s ∧
      cond t 14 = condHolds 14 (cmpSpec (dword s 13) 113) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb4d
    (cmp_r32_imm8_rex_effect_step 0x100000b49 0x41 0xfd 0x71 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b49 0x41 0xfd 0x71 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 113 := sameFlags e.flags
    rw [CoreTransfer.cond,f]

private theorem xb4d [DataModel σ] (h : Cursor stringCode origin s 0xb4d) :
    ∃ t, Cursor stringCode origin t (if cond s 14 then 0xb9e else 0xb4f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 14 then 0xb9e else 0xb4f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b4d) (jcc_rel8_effect_step 0x100000b4d 14 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b4d) (jcc_rel8_effect_exact 0x100000b4d 14 0x4f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 14 then pcAt 0xb9e else pcAt 0xb4f) = _; cases cond s 14 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb4f (h : Cursor stringCode origin s 0xb4f) :
    ∃ t, Cursor stringCode origin t 0xb53 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 13 == 114) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb53
    (cmp_r32_imm8_rex_effect_step 0x100000b4f 0x41 0xfd 0x72 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b4f 0x41 0xfd 0x72 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 114 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xb53 [DataModel σ] (h : Cursor stringCode origin s 0xb53) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xbb6 else 0xb55) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xbb6 else 0xb55)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b53) (jcc_rel8_effect_step 0x100000b53 4 0x61) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b53) (jcc_rel8_effect_exact 0x100000b53 4 0x61) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xbb6 else pcAt 0xb55) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb55 (h : Cursor stringCode origin s 0xb55) :
    ∃ t, Cursor stringCode origin t 0xb59 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 13 == 116) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb59
    (cmp_r32_imm8_rex_effect_step 0x100000b55 0x41 0xfd 0x74 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b55 0x41 0xfd 0x74 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 116 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xb59 [DataModel σ] (h : Cursor stringCode origin s 0xb59) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xbc6 else 0xb5b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xbc6 else 0xb5b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b59) (jcc_rel8_effect_step 0x100000b59 4 0x6b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b59) (jcc_rel8_effect_exact 0x100000b59 4 0x6b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xbc6 else pcAt 0xb5b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb5b (h : Cursor stringCode origin s 0xb5b) :
    ∃ t, Cursor stringCode origin t 0xb5f ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 13 == 117) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb5f
    (cmp_r32_imm8_rex_effect_step 0x100000b5b 0x41 0xfd 0x75 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b5b 0x41 0xfd 0x75 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 117 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xb5f [DataModel σ] (h : Cursor stringCode origin s 0xb5f) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xab0 else 0xb65) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xab0 else 0xb65)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b5f) (jcc_rel32_effect_step 0x100000b5f 5 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b5f) (jcc_rel32_effect_exact 0x100000b5f 5 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xab0 else pcAt 0xb65) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb81 (h : Cursor stringCode origin s 0xb81) :
    ∃ t, Cursor stringCode origin t 0xb84 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 1).toNat ≤ 58) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb84
    (cmp_r32_imm8_effect_step 0x100000b81 0xf9 0x3a (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000b81 0xf9 0x3a (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) 58 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xb84 [DataModel σ] (h : Cursor stringCode origin s 0xb84) :
    ∃ t, Cursor stringCode origin t (if cond s 7 then 0xb8c else 0xb86) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xb8c else 0xb86)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b84) (jcc_rel8_effect_step 0x100000b84 7 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b84) (jcc_rel8_effect_exact 0x100000b84 7 0x6) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xb8c else pcAt 0xb86) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb8c (h : Cursor stringCode origin s 0xb8c) :
    ∃ t, Cursor stringCode origin t 0xb90 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 13 == 98) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb90
    (cmp_r32_imm8_rex_effect_step 0x100000b8c 0x41 0xfd 0x62 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b8c 0x41 0xfd 0x62 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 98 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xb90 [DataModel σ] (h : Cursor stringCode origin s 0xb90) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xab0 else 0xb96) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xab0 else 0xb96)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b90) (jcc_rel32_effect_step 0x100000b90 5 0xffffff1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b90) (jcc_rel32_effect_exact 0x100000b90 5 0xffffff1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xab0 else pcAt 0xb96) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb9e (h : Cursor stringCode origin s 0xb9e) :
    ∃ t, Cursor stringCode origin t 0xba2 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 13 == 102) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xba2
    (cmp_r32_imm8_rex_effect_step 0x100000b9e 0x41 0xfd 0x66 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000b9e 0x41 0xfd 0x66 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 102 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xba2 [DataModel σ] (h : Cursor stringCode origin s 0xba2) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xbbe else 0xba4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xbbe else 0xba4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ba2) (jcc_rel8_effect_step 0x100000ba2 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ba2) (jcc_rel8_effect_exact 0x100000ba2 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xbbe else pcAt 0xba4) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xba4 (h : Cursor stringCode origin s 0xba4) :
    ∃ t, Cursor stringCode origin t 0xba8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 13 == 110) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xba8
    (cmp_r32_imm8_rex_effect_step 0x100000ba4 0x41 0xfd 0x6e (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000ba4 0x41 0xfd 0x6e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 110 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xba8 [DataModel σ] (h : Cursor stringCode origin s 0xba8) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xab0 else 0xbae) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xab0 else 0xbae)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ba8) (jcc_rel32_effect_step 0x100000ba8 5 0xffffff02) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ba8) (jcc_rel32_effect_exact 0x100000ba8 5 0xffffff02) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xab0 else pcAt 0xbae) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb7d (h : Cursor stringCode origin s 0xb7d) :
    ∃ t, Cursor stringCode origin t 0xb81 ∧
      gpr t = setReg (gpr s) 1 (((gpr s 13 + (-34#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb81
    (lea_r32_rex_effect_step 0x100000b7d 0x41 (by decide) 1 (.base 13 (.d8 0xde)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000b7d 0x41 (by decide) 1 (.base 13 (.d8 0xde)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xb86 (h : Cursor stringCode origin s 0xb86) :
    ∃ t, Cursor stringCode origin t 0xb8a ∧
      gpr t = gpr s ∧
      cond t 2 = (gpr s 15).getLsbD (bitOffset (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb8a
    (bt_r64_r64_effect_step 0x100000b86 0x49 (by decide) 0xcf (by decide))
    (bt_r64_r64_effect_exact 0x100000b86 0x49 (by decide) 0xcf (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · rw [CoreTransfer.cond,condHolds_2]
    exact e.flags.1

private theorem xb8a [DataModel σ] (h : Cursor stringCode origin s 0xb8a) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xbcc else 0xb8c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xbcc else 0xb8c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b8a) (jcc_rel8_effect_step 0x100000b8a 2 0x40) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b8a) (jcc_rel8_effect_exact 0x100000b8a 2 0x40) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xbcc else pcAt 0xb8c) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb96 (h : Cursor stringCode origin s 0xb96) :
    ∃ t, Cursor stringCode origin t 0xb9c ∧
      gpr t = setReg (gpr s) 13 (8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb9c
    (mov_r32_imm32_rex_effect_step 0x100000b96 0x41 0xbd (by decide) (by decide) 0x8)
    (mov_r32_imm32_rex_effect_exact 0x100000b96 0x41 0xbd (by decide) (by decide) 0x8)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xb9c [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xb9c) :
    ∃ t, Cursor stringCode origin t 0xbcc ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcc
    (jmp_rel8_effect_step_data 0x100000b9c 0x2e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000b9c 0x2e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbae (h : Cursor stringCode origin s 0xbae) :
    ∃ t, Cursor stringCode origin t 0xbb4 ∧
      gpr t = setReg (gpr s) 13 (10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbb4
    (mov_r32_imm32_rex_effect_step 0x100000bae 0x41 0xbd (by decide) (by decide) 0xa)
    (mov_r32_imm32_rex_effect_exact 0x100000bae 0x41 0xbd (by decide) (by decide) 0xa)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xbb4 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xbb4) :
    ∃ t, Cursor stringCode origin t 0xbcc ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcc
    (jmp_rel8_effect_step_data 0x100000bb4 0x16 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000bb4 0x16 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbb6 (h : Cursor stringCode origin s 0xbb6) :
    ∃ t, Cursor stringCode origin t 0xbbc ∧
      gpr t = setReg (gpr s) 13 (13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbbc
    (mov_r32_imm32_rex_effect_step 0x100000bb6 0x41 0xbd (by decide) (by decide) 0xd)
    (mov_r32_imm32_rex_effect_exact 0x100000bb6 0x41 0xbd (by decide) (by decide) 0xd)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xbbc [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xbbc) :
    ∃ t, Cursor stringCode origin t 0xbcc ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcc
    (jmp_rel8_effect_step_data 0x100000bbc 0xe (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000bbc 0xe (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbbe (h : Cursor stringCode origin s 0xbbe) :
    ∃ t, Cursor stringCode origin t 0xbc4 ∧
      gpr t = setReg (gpr s) 13 (12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbc4
    (mov_r32_imm32_rex_effect_step 0x100000bbe 0x41 0xbd (by decide) (by decide) 0xc)
    (mov_r32_imm32_rex_effect_exact 0x100000bbe 0x41 0xbd (by decide) (by decide) 0xc)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xbc4 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xbc4) :
    ∃ t, Cursor stringCode origin t 0xbcc ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcc
    (jmp_rel8_effect_step_data 0x100000bc4 0x6 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000bc4 0x6 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbc6 (h : Cursor stringCode origin s 0xbc6) :
    ∃ t, Cursor stringCode origin t 0xbcc ∧
      gpr t = setReg (gpr s) 13 (9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcc
    (mov_r32_imm32_rex_effect_step 0x100000bc6 0x41 0xbd (by decide) (by decide) 0x9)
    (mov_r32_imm32_rex_effect_exact 0x100000bc6 0x41 0xbd (by decide) (by decide) 0x9)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xbcc [DataModel σ] (h : Binary.Site stringCode s 0xbcc)
    (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, PutBlock s t 0xbcf (gpr s 6 + 0) (octet s 13) := by
  refine ToolsTrace.putBlock (n := 8) h 0xbcf w (octet s 13)
    (mov_m8_r8_rex_effect_step_data 0x100000bcc 0x44 (by decide) 5 (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000bcc 0x44 (by decide) 5 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xb65 (h : Cursor stringCode origin s 0xb65) :
    ∃ t, Cursor stringCode origin t 0xb68 ∧
      gpr t = setReg (gpr s) 9 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb68
    (mov_r64_r64_effect_step 0x100000b65 0x49 0xc9 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000b65 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem xb68 (h : Cursor stringCode origin s 0xb68) :
    ∃ t, Cursor stringCode origin t 0xb6b ∧
      gpr t = setReg (gpr s) 9 (gpr s 9 - gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb6b
    (sub_r64_r64_effect_step 0x100000b68 0x4d 0xc1 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100000b68 0x4d 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xb6b (h : Cursor stringCode origin s 0xb6b) :
    ∃ t, Cursor stringCode origin t 0xb6f ∧
      gpr t = gpr s ∧
      cond t 13 = !(decide ((gpr s 9).toInt < (4 : BitVec 64).toInt)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb6f
    (cmp_r64_imm8_effect_step 0x100000b6b 0x49 0xf9 0x4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000b6b 0x49 0xf9 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 9) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_13,f,← Refine.cmpSpec_lt]
    exact (show ∀ a b : Bool, (a == b) = !(a != b) by decide) _ _

private theorem xb6f [DataModel σ] (h : Cursor stringCode origin s 0xb6f) :
    ∃ t, Cursor stringCode origin t (if cond s 13 then 0xbd9 else 0xb71) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 13 then 0xbd9 else 0xb71)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000b6f) (jcc_rel8_effect_step 0x100000b6f 13 0x68) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000b6f) (jcc_rel8_effect_exact 0x100000b6f 13 0x68) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 13 then pcAt 0xbd9 else pcAt 0xb71) = _; cases cond s 13 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb71 (h : Cursor stringCode origin s 0xb71) :
    ∃ t, Cursor stringCode origin t 0xb73 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xb73
    (xor_r32_r32_effect_step 0x100000b71 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000b71 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xb73 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xb73) :
    ∃ t, Cursor stringCode origin t 0xc83 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc83
    (jmp_rel32_effect_step_data 0x100000b73 0x10b (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000b73 0x10b (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbd9 (h : Cursor stringCode origin s 0xbd9) :
    ∃ t, Cursor stringCode origin t 0xbdd ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbdd
    (add_r64_imm8_effect_step 0x100000bd9 0x48 0xc2 0x3 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000bd9 0x48 0xc2 0x3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xbdd (h : Cursor stringCode origin s 0xbdd) :
    ∃ t, Cursor stringCode origin t 0xbe0 ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbe0
    (xor_r32_r32_rex_effect_step 0x100000bdd 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000bdd 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem xbe0 (h : Cursor stringCode origin s 0xbe0) :
    ∃ t, Cursor stringCode origin t 0xbe3 ∧
      gpr t = setReg (gpr s) 10 ((dword s 10 ^^^ dword s 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbe3
    (xor_r32_r32_rex_effect_step 0x100000be0 0x45 0xd2 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000be0 0x45 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

private theorem xbe3 (h : Cursor stringCode origin s 0xbe3) :
    ∃ t, Cursor stringCode origin t 0xbe6 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 ^^^ dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbe6
    (xor_r32_r32_rex_effect_step 0x100000be3 0x45 0xc9 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000be3 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xbe6 (h : Cursor stringCode origin s 0xbe6) :
    ∃ t, Cursor stringCode origin t 0xbf0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbf0
    (nop_m_effect_step 0x100000be6 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000be6 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbf0 [DataModel σ] (h : Binary.Site stringCode s 0xbf0)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xbf3 (gpr s 7 + 0) (gpr s 2) := by
  refine ToolsTrace.putBlock (n := 64) h 0xbf3 w (gpr s 2)
    (mov_m64_r64_effect_step_data 0x100000bf0 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000bf0 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xbf3 [DataModel σ] (h : Cursor stringCode origin s 0xbf3) (rd : DataReadable s (gpr s 2 + (-1#64)) 1) :
    ∃ t, Cursor stringCode origin t 0xbf8 ∧
      gpr t = setReg (gpr s) 11 ((memLoad s.external (gpr s 2 + (-1#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbf8
    (movzx_r32_m8_rex_effect_step_data 0x100000bf3 0x44 (by decide) 3 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000bf3 0x44 (by decide) 3 (.base 2 (.d8 0xff)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem xbf8 (h : Cursor stringCode origin s 0xbf8) :
    ∃ t, Cursor stringCode origin t 0xbfc ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 <<< 4).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbfc
    (shl_r32_imm8_rex_effect_step 0x100000bf8 0x41 0xe1 0x4 (by decide) (by decide) (by decide))
    (shl_r32_imm8_rex_effect_exact 0x100000bf8 0x41 0xe1 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xbfc (h : Cursor stringCode origin s 0xbfc) :
    ∃ t, Cursor stringCode origin t 0xc00 ∧
      gpr t = setReg (gpr s) 12 (((gpr s 11 + (-48#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc00
    (lea_r32_rex_effect_step 0x100000bfc 0x45 (by decide) 4 (.base 11 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000bfc 0x45 (by decide) 4 (.base 11 (.d8 0xd0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem xc00 (h : Cursor stringCode origin s 0xc00) :
    ∃ t, Cursor stringCode origin t 0xc04 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 12).toNat ≤ 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc04
    (cmp_r8_imm8_rex_effect_step 0x100000c00 0x41 0xfc 0x9 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000c00 0x41 0xfc 0x9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) 9 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xc04 [DataModel σ] (h : Cursor stringCode origin s 0xc04) :
    ∃ t, Cursor stringCode origin t (if cond s 7 then 0xc0f else 0xc06) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xc0f else 0xc06)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c04) (jcc_rel8_effect_step 0x100000c04 7 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c04) (jcc_rel8_effect_exact 0x100000c04 7 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xc0f else pcAt 0xc06) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc06 (h : Cursor stringCode origin s 0xc06) :
    ∃ t, Cursor stringCode origin t 0xc09 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc09
    (add_r32_r32_rex_effect_step 0x100000c06 0x45 0xd9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000c06 0x45 0xd9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xc09 (h : Cursor stringCode origin s 0xc09) :
    ∃ t, Cursor stringCode origin t 0xc0d ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + (-48#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc0d
    (add_r32_imm8_rex_effect_step 0x100000c09 0x41 0xc1 0xd0 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100000c09 0x41 0xc1 0xd0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xc0d [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xc0d) :
    ∃ t, Cursor stringCode origin t 0xc40 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc40
    (jmp_rel8_effect_step_data 0x100000c0d 0x31 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000c0d 0x31 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc0f (h : Cursor stringCode origin s 0xc0f) :
    ∃ t, Cursor stringCode origin t 0xc13 ∧
      gpr t = setReg (gpr s) 12 (((gpr s 11 + (-97#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc13
    (lea_r32_rex_effect_step 0x100000c0f 0x45 (by decide) 4 (.base 11 (.d8 0x9f)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000c0f 0x45 (by decide) 4 (.base 11 (.d8 0x9f)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem xc13 (h : Cursor stringCode origin s 0xc13) :
    ∃ t, Cursor stringCode origin t 0xc17 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 12).toNat ≤ 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc17
    (cmp_r8_imm8_rex_effect_step 0x100000c13 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000c13 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xc17 [DataModel σ] (h : Cursor stringCode origin s 0xc17) :
    ∃ t, Cursor stringCode origin t (if cond s 7 then 0xc22 else 0xc19) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xc22 else 0xc19)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c17) (jcc_rel8_effect_step 0x100000c17 7 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c17) (jcc_rel8_effect_exact 0x100000c17 7 0x9) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xc22 else pcAt 0xc19) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc19 (h : Cursor stringCode origin s 0xc19) :
    ∃ t, Cursor stringCode origin t 0xc1c ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc1c
    (add_r32_r32_rex_effect_step 0x100000c19 0x45 0xd9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000c19 0x45 0xd9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xc1c (h : Cursor stringCode origin s 0xc1c) :
    ∃ t, Cursor stringCode origin t 0xc20 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + (-87#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc20
    (add_r32_imm8_rex_effect_step 0x100000c1c 0x41 0xc1 0xa9 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100000c1c 0x41 0xc1 0xa9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xc20 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xc20) :
    ∃ t, Cursor stringCode origin t 0xc40 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc40
    (jmp_rel8_effect_step_data 0x100000c20 0x1e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000c20 0x1e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc22 (h : Cursor stringCode origin s 0xc22) :
    ∃ t, Cursor stringCode origin t 0xc26 ∧
      gpr t = setReg (gpr s) 12 (((gpr s 11 + (-65#64)).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc26
    (lea_r32_rex_effect_step 0x100000c22 0x45 (by decide) 4 (.base 11 (.d8 0xbf)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000c22 0x45 (by decide) 4 (.base 11 (.d8 0xbf)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem xc26 (h : Cursor stringCode origin s 0xc26) :
    ∃ t, Cursor stringCode origin t 0xc2a ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((octet s 12).toNat ≤ 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc2a
    (cmp_r8_imm8_rex_effect_step 0x100000c26 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    (cmp_r8_imm8_rex_effect_exact 0x100000c26 0x41 0xfc 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 12) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xc2a [DataModel σ] (h : Cursor stringCode origin s 0xc2a) :
    ∃ t, Cursor stringCode origin t (if cond s 7 then 0xc62 else 0xc2c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xc62 else 0xc2c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c2a) (jcc_rel8_effect_step 0x100000c2a 7 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c2a) (jcc_rel8_effect_exact 0x100000c2a 7 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xc62 else pcAt 0xc2c) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc2c (h : Cursor stringCode origin s 0xc2c) :
    ∃ t, Cursor stringCode origin t 0xc2f ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc2f
    (add_r32_r32_rex_effect_step 0x100000c2c 0x45 0xd9 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000c2c 0x45 0xd9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xc2f (h : Cursor stringCode origin s 0xc2f) :
    ∃ t, Cursor stringCode origin t 0xc33 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 + (-55#32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc33
    (add_r32_imm8_rex_effect_step 0x100000c2f 0x41 0xc1 0xc9 (by decide) (by decide) (by decide))
    (add_r32_imm8_rex_effect_exact 0x100000c2f 0x41 0xc1 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem xc33 (h : Cursor stringCode origin s 0xc33) :
    ∃ t, Cursor stringCode origin t 0xc40 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc40
    (nop_m_effect_step 0x100000c33 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000c33 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc40 (h : Cursor stringCode origin s 0xc40) :
    ∃ t, Cursor stringCode origin t 0xc43 ∧
      gpr t = setReg (gpr s) 11 (mergeGPR 8 1 (gpr s 11)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc43
    (mov_r8_imm8_rex_effect_step 0x100000c40 0x41 (by decide) 0xb3 (by decide) 0x1)
    (mov_r8_imm8_rex_effect_exact 0x100000c40 0x41 (by decide) 0xb3 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem xc43 (h : Cursor stringCode origin s 0xc43) :
    ∃ t, Cursor stringCode origin t 0xc46 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 11 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc46
    (test_r8_r8_rex_effect_step 0x100000c43 0x45 0xdb (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000c43 0x45 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 11 &&& octet s 11) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xc46 [DataModel σ] (h : Cursor stringCode origin s 0xc46) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xc6a else 0xc48) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xc6a else 0xc48)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c46) (jcc_rel8_effect_step 0x100000c46 4 0x22) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c46) (jcc_rel8_effect_exact 0x100000c46 4 0x22) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xc6a else pcAt 0xc48) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc48 (h : Cursor stringCode origin s 0xc48) :
    ∃ t, Cursor stringCode origin t 0xc4c ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 10).toNat < 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc4c
    (cmp_r32_imm8_rex_effect_step 0x100000c48 0x41 0xfa 0x3 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000c48 0x41 0xfa 0x3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 10) 3 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem xc4c (h : Cursor stringCode origin s 0xc4c) :
    ∃ t, Cursor stringCode origin t 0xc50 ∧
      gpr t = setReg (gpr s) 11 (((gpr s 10 + 1).setWidth 32).setWidth 64) ∧
      cond t 3 = cond s 3 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc50
    (lea_r32_rex_effect_step 0x100000c4c 0x45 (by decide) 3 (.base 10 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r32_rex_effect_exact 0x100000c4c 0x45 (by decide) 3 (.base 10 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 11) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 11,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xc50 (h : Cursor stringCode origin s 0xc50) :
    ∃ t, Cursor stringCode origin t 0xc54 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (if cond s 3 then 1 else 0) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc54
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x100000c50 3 0x41 (by decide) 0xc0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x100000c50 3 0x41 (by decide) 0xc0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xc54 (h : Cursor stringCode origin s 0xc54) :
    ∃ t, Cursor stringCode origin t 0xc57 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc57
    (inc_r64_effect_step 0x100000c54 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000c54 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xc57 (h : Cursor stringCode origin s 0xc57) :
    ∃ t, Cursor stringCode origin t 0xc5a ∧
      gpr t = setReg (gpr s) 10 ((dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc5a
    (mov_r32_r32_rex_effect_step 0x100000c57 0x45 0xda (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000c57 0x45 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xc5a (h : Cursor stringCode origin s 0xc5a) :
    ∃ t, Cursor stringCode origin t 0xc5e ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 11 == 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc5e
    (cmp_r32_imm8_rex_effect_step 0x100000c5a 0x41 0xfb 0x4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000c5a 0x41 0xfb 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 11) 4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xc5e [DataModel σ] (h : Cursor stringCode origin s 0xc5e) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xbf0 else 0xc60) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xbf0 else 0xc60)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c5e) (jcc_rel8_effect_step 0x100000c5e 5 0x90) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c5e) (jcc_rel8_effect_exact 0x100000c5e 5 0x90) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xbf0 else pcAt 0xc60) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc60 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xc60) :
    ∃ t, Cursor stringCode origin t 0xc6a ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc6a
    (jmp_rel8_effect_step_data 0x100000c60 0x8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000c60 0x8 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc62 (h : Cursor stringCode origin s 0xc62) :
    ∃ t, Cursor stringCode origin t 0xc65 ∧
      gpr t = setReg (gpr s) 11 ((dword s 11 ^^^ dword s 11).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc65
    (xor_r32_r32_rex_effect_step 0x100000c62 0x45 0xdb (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000c62 0x45 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl

private theorem xc65 (h : Cursor stringCode origin s 0xc65) :
    ∃ t, Cursor stringCode origin t 0xc68 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 11 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc68
    (test_r8_r8_rex_effect_step 0x100000c65 0x45 0xdb (by decide) (by decide))
    (test_r8_r8_rex_effect_exact 0x100000c65 0x45 0xdb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 11 &&& octet s 11) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem xc68 [DataModel σ] (h : Cursor stringCode origin s 0xc68) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xc48 else 0xc6a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xc48 else 0xc6a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c68) (jcc_rel8_effect_step 0x100000c68 5 0xde) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c68) (jcc_rel8_effect_exact 0x100000c68 5 0xde) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xc48 else pcAt 0xc6a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc6a (h : Cursor stringCode origin s 0xc6a) :
    ∃ t, Cursor stringCode origin t 0xc6e ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 8 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc6e
    (test_r8_imm8_effect_step 0x100000c6a 0x41 0xc0 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_effect_exact 0x100000c6a 0x41 0xc0 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 8 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

private theorem xc6e (h : Cursor stringCode origin s 0xc6e) :
    ∃ t, Cursor stringCode origin t 0xc72 ∧
      gpr t = setReg (gpr s) 13 ((if cond s 5 then dword s 9 else dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc72
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000c6e 5 0x45 (by decide) 0xe9 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000c6e 5 0x45 (by decide) 0xe9 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem xc72 (h : Cursor stringCode origin s 0xc72) :
    ∃ t, Cursor stringCode origin t 0xc76 ∧
      gpr t = setReg (gpr s) 2 ((octet s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc76
    (movzx_r32_r8_rex_effect_step 0x100000c72 0x41 (by decide) 0xd0 (by decide))
    (movzx_r32_r8_rex_effect_exact 0x100000c72 0x41 (by decide) 0xd0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xc76 (h : Cursor stringCode origin s 0xc76) :
    ∃ t, Cursor stringCode origin t 0xc79 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 &&& 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc79
    (and_r32_imm8_effect_step 0x100000c76 0xe2 0x1 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000c76 0xe2 0x1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xc79 (h : Cursor stringCode origin s 0xc79) :
    ∃ t, Cursor stringCode origin t 0xc7d ∧
      gpr t = setReg (gpr s) 10 (gpr s 5 + (-44#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc7d
    (lea_r64_effect_step 0x100000c79 0x4c (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000c79 0x4c (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xc7d (h : Cursor stringCode origin s 0xc7d) :
    ∃ t, Cursor stringCode origin t 0xc83 ∧
      gpr t = setReg (gpr s) 11 (0xe0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc83
    (mov_r32_imm32_rex_effect_step 0x100000c7d 0x41 0xbb (by decide) (by decide) 0xe0)
    (mov_r32_imm32_rex_effect_exact 0x100000c7d 0x41 0xbb (by decide) (by decide) 0xe0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem xc83 (h : Cursor stringCode origin s 0xc83) :
    ∃ t, Cursor stringCode origin t 0xc85 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc85
    (test_r32_r32_effect_step 0x100000c83 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x100000c83 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xc85 [DataModel σ] (h : Cursor stringCode origin s 0xc85) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab0 else 0xc8b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab0 else 0xc8b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c85) (jcc_rel32_effect_step 0x100000c85 4 0xfffffe25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c85) (jcc_rel32_effect_exact 0x100000c85 4 0xfffffe25) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab0 else pcAt 0xc8b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc8b (h : Cursor stringCode origin s 0xc8b) :
    ∃ t, Cursor stringCode origin t 0xc8e ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 13 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc8e
    (test_r32_r32_rex_effect_step 0x100000c8b 0x45 0xed (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000c8b 0x45 0xed (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 13 &&& dword s 13) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xc8e [DataModel σ] (h : Cursor stringCode origin s 0xc8e) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab0 else 0xc94) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab0 else 0xc94)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000c8e) (jcc_rel32_effect_step 0x100000c8e 4 0xfffffe1c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000c8e) (jcc_rel32_effect_exact 0x100000c8e 4 0xfffffe1c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab0 else pcAt 0xc94) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc94 (h : Cursor stringCode origin s 0xc94) :
    ∃ t, Cursor stringCode origin t 0xc97 ∧
      gpr t = setReg (gpr s) 2 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc97
    (mov_r32_r32_rex_effect_step 0x100000c94 0x44 0xea (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000c94 0x44 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xc97 (h : Cursor stringCode origin s 0xc97) :
    ∃ t, Cursor stringCode origin t 0xc9d ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 &&& 0xfffffc00).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xc9d
    (and_r32_imm32_effect_step 0x100000c97 0xe2 0xfffffc00 (by decide) (by decide))
    (and_r32_imm32_effect_exact 0x100000c97 0xe2 0xfffffc00 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xc9d (h : Cursor stringCode origin s 0xc9d) :
    ∃ t, Cursor stringCode origin t 0xca3 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 56320) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xca3
    (cmp_r32_imm32_effect_step 0x100000c9d 0xfa 0xdc00 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000c9d 0xfa 0xdc00 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 56320 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xca3 [DataModel σ] (h : Cursor stringCode origin s 0xca3) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab0 else 0xca9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab0 else 0xca9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000ca3) (jcc_rel32_effect_step 0x100000ca3 4 0xfffffe07) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000ca3) (jcc_rel32_effect_exact 0x100000ca3 4 0xfffffe07) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab0 else pcAt 0xca9) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xca9 (h : Cursor stringCode origin s 0xca9) :
    ∃ t, Cursor stringCode origin t 0xcaf ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 2 == 55296) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcaf
    (cmp_r32_imm32_effect_step 0x100000ca9 0xfa 0xd800 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000ca9 0xfa 0xd800 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 55296 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xcaf [DataModel σ] (h : Cursor stringCode origin s 0xcaf) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xd65 else 0xcb5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xd65 else 0xcb5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000caf) (jcc_rel32_effect_step 0x100000caf 5 0xb0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000caf) (jcc_rel32_effect_exact 0x100000caf 5 0xb0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xd65 else pcAt 0xcb5) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd65 (h : Cursor stringCode origin s 0xd65) :
    ∃ t, Cursor stringCode origin t 0xd6c ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 13).toNat < 65536) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd6c
    (cmp_r32_imm32_rex_effect_step 0x100000d65 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000d65 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 65536 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xd6c [DataModel σ] (h : Cursor stringCode origin s 0xd6c) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xd94 else 0xd6e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xd94 else 0xd6e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d6c) (jcc_rel8_effect_step 0x100000d6c 2 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d6c) (jcc_rel8_effect_exact 0x100000d6c 2 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xd94 else pcAt 0xd6e) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd7c (h : Cursor stringCode origin s 0xd7c) :
    ∃ t, Cursor stringCode origin t 0xd83 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 13).toNat < 2048) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd83
    (cmp_r32_imm32_rex_effect_step 0x100000d7c 0x41 0xfd 0x800 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000d7c 0x41 0xfd 0x800 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 2048 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem xd83 [DataModel σ] (h : Cursor stringCode origin s 0xd83) :
    ∃ t, Cursor stringCode origin t (if cond s 3 then 0xd9d else 0xd85) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0xd9d else 0xd85)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d83) (jcc_rel8_effect_step 0x100000d83 3 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d83) (jcc_rel8_effect_exact 0x100000d83 3 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0xd9d else pcAt 0xd85) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd85 (h : Cursor stringCode origin s 0xd85) :
    ∃ t, Cursor stringCode origin t 0xd8c ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 13).toNat < 128) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd8c
    (cmp_r32_imm32_rex_effect_step 0x100000d85 0x41 0xfd 0x80 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000d85 0x41 0xfd 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 128 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xd8c [DataModel σ] (h : Cursor stringCode origin s 0xd8c) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xbcc else 0xd92) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xbcc else 0xd92)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d8c) (jcc_rel32_effect_step 0x100000d8c 2 0xfffffe3a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d8c) (jcc_rel32_effect_exact 0x100000d8c 2 0xfffffe3a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xbcc else pcAt 0xd92) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd94 (h : Cursor stringCode origin s 0xd94) :
    ∃ t, Cursor stringCode origin t 0xd9b ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 13).toNat < 2048) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd9b
    (cmp_r32_imm32_rex_effect_step 0x100000d94 0x41 0xfd 0x800 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000d94 0x41 0xfd 0x800 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 2048 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xd9b [DataModel σ] (h : Cursor stringCode origin s 0xd9b) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xd85 else 0xd9d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xd85 else 0xd9d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d9b) (jcc_rel8_effect_step 0x100000d9b 2 0xe8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d9b) (jcc_rel8_effect_exact 0x100000d9b 2 0xe8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xd85 else pcAt 0xd9d) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xdbd (h : Cursor stringCode origin s 0xdbd) :
    ∃ t, Cursor stringCode origin t 0xdc4 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 13).toNat < 128) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdc4
    (cmp_r32_imm32_rex_effect_step 0x100000dbd 0x41 0xfd 0x80 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000dbd 0x41 0xfd 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 128 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xdc4 [DataModel σ] (h : Cursor stringCode origin s 0xdc4) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xbcc else 0xdca) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xbcc else 0xdca)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000dc4) (jcc_rel32_effect_step 0x100000dc4 2 0xfffffe02) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000dc4) (jcc_rel32_effect_exact 0x100000dc4 2 0xfffffe02) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xbcc else pcAt 0xdca) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd6e (h : Cursor stringCode origin s 0xd6e) :
    ∃ t, Cursor stringCode origin t 0xd71 ∧
      gpr t = setReg (gpr s) 1 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd71
    (mov_r32_r32_rex_effect_step 0x100000d6e 0x44 0xe9 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000d6e 0x44 0xe9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xd71 (h : Cursor stringCode origin s 0xd71) :
    ∃ t, Cursor stringCode origin t 0xd74 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 >>> 18).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd74
    (shr_r32_imm8_effect_step 0x100000d71 0xe9 0x12 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000d71 0xe9 0x12 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xd74 (h : Cursor stringCode origin s 0xd74) :
    ∃ t, Cursor stringCode origin t 0xd77 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (octet s 1 ||| 0xf0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd77
    (or_r8_imm8_effect_step 0x100000d74 0xc9 0xf0 (by decide) (by decide) (by decide))
    (or_r8_imm8_effect_exact 0x100000d74 0xc9 0xf0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xd77 [DataModel σ] (h : Binary.Site stringCode s 0xd77)
    (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, PutBlock s t 0xd79 (gpr s 6 + 0) (octet s 1) := by
  refine ToolsTrace.putBlock (n := 8) h 0xd79 w (octet s 1)
    (mov_m8_r8_effect_step_data 0x100000d77 1 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000d77 1 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xd79 (h : Cursor stringCode origin s 0xd79) :
    ∃ t, Cursor stringCode origin t 0xd7c ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd7c
    (inc_r64_effect_step 0x100000d79 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000d79 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem xdb8 [DataModel σ] (h : Binary.Site stringCode s 0xdb8)
    (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, PutBlock s t 0xdba (gpr s 6 + 0) (octet s 2) := by
  refine ToolsTrace.putBlock (n := 8) h 0xdba w (octet s 2)
    (mov_m8_r8_effect_step_data 0x100000db8 2 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000db8 2 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xdba (h : Cursor stringCode origin s 0xdba) :
    ∃ t, Cursor stringCode origin t 0xdbd ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdbd
    (inc_r64_effect_step 0x100000dba 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000dba 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem xde7 [DataModel σ] (h : Binary.Site stringCode s 0xde7)
    (w : DataWritable s (gpr s 6 + 0) 1) :
    ∃ t, PutBlock s t 0xde9 (gpr s 6 + 0) (octet s 2) := by
  refine ToolsTrace.putBlock (n := 8) h 0xde9 w (octet s 2)
    (mov_m8_r8_effect_step_data 0x100000de7 2 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x100000de7 2 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xde9 (h : Cursor stringCode origin s 0xde9) :
    ∃ t, Cursor stringCode origin t 0xdec ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdec
    (inc_r64_effect_step 0x100000de9 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000de9 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem xd92 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xd92) :
    ∃ t, Cursor stringCode origin t 0xdca ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdca
    (jmp_rel8_effect_step_data 0x100000d92 0x36 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000d92 0x36 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd9d (h : Cursor stringCode origin s 0xd9d) :
    ∃ t, Cursor stringCode origin t 0xda4 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 13).toNat < 65536) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xda4
    (cmp_r32_imm32_rex_effect_step 0x100000d9d 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000d9d 0x41 0xfd 0x10000 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 65536 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xda4 (h : Cursor stringCode origin s 0xda4) :
    ∃ t, Cursor stringCode origin t 0xda9 ∧
      gpr t = setReg (gpr s) 1 (0x80) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xda9
    (mov_r32_imm32_effect_step 0x100000da4 0xb9 (by decide) 0x80)
    (mov_r32_imm32_effect_exact 0x100000da4 0xb9 (by decide) 0x80)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xda9 (h : Cursor stringCode origin s 0xda9) :
    ∃ t, Cursor stringCode origin t 0xdad ∧
      gpr t = setReg (gpr s) 1 ((if cond s 2 then dword s 11 else dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdad
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000da9 2 0x41 (by decide) 0xcb (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000da9 2 0x41 (by decide) 0xcb (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xdad (h : Cursor stringCode origin s 0xdad) :
    ∃ t, Cursor stringCode origin t 0xdb0 ∧
      gpr t = setReg (gpr s) 2 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdb0
    (mov_r32_r32_rex_effect_step 0x100000dad 0x44 0xea (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000dad 0x44 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xdb0 (h : Cursor stringCode origin s 0xdb0) :
    ∃ t, Cursor stringCode origin t 0xdb3 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 >>> 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdb3
    (shr_r32_imm8_effect_step 0x100000db0 0xea 0xc (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000db0 0xea 0xc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xdb3 (h : Cursor stringCode origin s 0xdb3) :
    ∃ t, Cursor stringCode origin t 0xdb6 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 &&& 63).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdb6
    (and_r32_imm8_effect_step 0x100000db3 0xe2 0x3f (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000db3 0xe2 0x3f (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xdb6 (h : Cursor stringCode origin s 0xdb6) :
    ∃ t, Cursor stringCode origin t 0xdb8 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ||| dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdb8
    (or_r32_r32_effect_step 0x100000db6 0xca (by decide))
    (or_r32_r32_effect_exact 0x100000db6 0xca (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xdd9 (h : Cursor stringCode origin s 0xdd9) :
    ∃ t, Cursor stringCode origin t 0xddc ∧
      gpr t = setReg (gpr s) 2 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xddc
    (mov_r32_r32_rex_effect_step 0x100000dd9 0x44 0xea (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000dd9 0x44 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xddc (h : Cursor stringCode origin s 0xddc) :
    ∃ t, Cursor stringCode origin t 0xddf ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 >>> 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xddf
    (shr_r32_imm8_effect_step 0x100000ddc 0xea 0x6 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100000ddc 0xea 0x6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xddf (h : Cursor stringCode origin s 0xddf) :
    ∃ t, Cursor stringCode origin t 0xde2 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 &&& 63).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xde2
    (and_r32_imm8_effect_step 0x100000ddf 0xe2 0x3f (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100000ddf 0xe2 0x3f (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xde2 (h : Cursor stringCode origin s 0xde2) :
    ∃ t, Cursor stringCode origin t 0xde4 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ||| dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xde4
    (or_r32_r32_effect_step 0x100000de2 0xca (by decide))
    (or_r32_r32_effect_exact 0x100000de2 0xca (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xdca (h : Cursor stringCode origin s 0xdca) :
    ∃ t, Cursor stringCode origin t 0xdcc ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdcc
    (xor_r32_r32_effect_step 0x100000dca 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000dca 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xdcc (h : Cursor stringCode origin s 0xdcc) :
    ∃ t, Cursor stringCode origin t 0xdd3 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 13).toNat < 2048) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdd3
    (cmp_r32_imm32_rex_effect_step 0x100000dcc 0x41 0xfd 0x800 (by decide) (by decide) (by decide))
    (cmp_r32_imm32_rex_effect_exact 0x100000dcc 0x41 0xfd 0x800 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) 2048 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xdd3 (h : Cursor stringCode origin s 0xdd3) :
    ∃ t, Cursor stringCode origin t 0xdd6 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 2 then 1 else 0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdd6
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000dd3 2 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000dd3 2 0xc1 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xdd6 (h : Cursor stringCode origin s 0xdd6) :
    ∃ t, Cursor stringCode origin t 0xdd9 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 <<< 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdd9
    (shl_r32_imm8_effect_step 0x100000dd6 0xe1 0x6 (by decide) (by decide))
    (shl_r32_imm8_effect_exact 0x100000dd6 0xe1 0x6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xde4 (h : Cursor stringCode origin s 0xde4) :
    ∃ t, Cursor stringCode origin t 0xde7 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (octet s 2 ||| 128) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xde7
    (or_r8_imm8_effect_step 0x100000de4 0xca 0x80 (by decide) (by decide) (by decide))
    (or_r8_imm8_effect_exact 0x100000de4 0xca 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xdec (h : Cursor stringCode origin s 0xdec) :
    ∃ t, Cursor stringCode origin t 0xdf0 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 &&& 63).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdf0
    (and_r32_imm8_rex_effect_step 0x100000dec 0x41 0xe5 0x3f (by decide) (by decide) (by decide))
    (and_r32_imm8_rex_effect_exact 0x100000dec 0x41 0xe5 0x3f (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem xdf0 (h : Cursor stringCode origin s 0xdf0) :
    ∃ t, Cursor stringCode origin t 0xdf7 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ||| 128).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdf7
    (or_r32_imm32_rex_effect_step 0x100000df0 0x41 0xcd 0x80 (by decide) (by decide) (by decide))
    (or_r32_imm32_rex_effect_exact 0x100000df0 0x41 0xcd 0x80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem xdf7 [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xdf7) :
    ∃ t, Cursor stringCode origin t 0xbcc ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xbcc
    (jmp_rel32_effect_step_data 0x100000df7 0xfffffdd0 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000df7 0xfffffdd0 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xcb5 [DataModel σ] (h : Cursor stringCode origin s 0xcb5) (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, Cursor stringCode origin t 0xcb8 ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcb8
    (mov_r64_m64_effect_step_data 0x100000cb5 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000cb5 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xcb8 (h : Cursor stringCode origin s 0xcb8) :
    ∃ t, Cursor stringCode origin t 0xcbb ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 8 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcbb
    (cmp_r64_r64_effect_step 0x100000cb8 0x49 0xc8 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000cb8 0x49 0xc8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xcbb [DataModel σ] (h : Cursor stringCode origin s 0xcbb) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xd4d else 0xcc1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xd4d else 0xcc1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cbb) (jcc_rel32_effect_step 0x100000cbb 4 0x8c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cbb) (jcc_rel32_effect_exact 0x100000cbb 4 0x8c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xd4d else pcAt 0xcc1) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xcc1 (h : Cursor stringCode origin s 0xcc1) :
    ∃ t, Cursor stringCode origin t 0xcc3 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcc3
    (xor_r32_r32_effect_step 0x100000cc1 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000cc1 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xcc3 [DataModel σ] (h : Cursor stringCode origin s 0xcc3) (rd : DataReadable s (gpr s 8 + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xcc7 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 8 + 0) 8 == 92) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcc7
    (cmp_m8_imm8_rex_effect_step_data 0x100000cc3 0x41 (by decide) (.base 8 .none) (by decide) (by decide) (by decide) 0x5c)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000cc3 0x41 (by decide) (.base 8 .none) (by decide) (by decide) (by decide) 0x5c)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 8 + 0) 8) 92 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xcc7 [DataModel σ] (h : Cursor stringCode origin s 0xcc7) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xd5b else 0xccd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xd5b else 0xccd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cc7) (jcc_rel32_effect_step 0x100000cc7 5 0x8e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cc7) (jcc_rel32_effect_exact 0x100000cc7 5 0x8e) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xd5b else pcAt 0xccd) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xccd (h : Cursor stringCode origin s 0xccd) :
    ∃ t, Cursor stringCode origin t 0xcd1 ∧
      gpr t = setReg (gpr s) 9 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcd1
    (lea_r64_effect_step 0x100000ccd 0x4d (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000ccd 0x4d (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem xcd1 [DataModel σ] (h : Binary.Site stringCode s 0xcd1)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xcd4 (gpr s 7 + 0) (gpr s 9) := by
  refine ToolsTrace.putBlock (n := 64) h 0xcd4 w (gpr s 9)
    (mov_m64_r64_effect_step_data 0x100000cd1 0x4c (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000cd1 0x4c (by decide) 1 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xcd4 (h : Cursor stringCode origin s 0xcd4) :
    ∃ t, Cursor stringCode origin t 0xcd7 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 9 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcd7
    (cmp_r64_r64_effect_step 0x100000cd4 0x49 0xc9 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000cd4 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 9) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem xcd7 [DataModel σ] (h : Cursor stringCode origin s 0xcd7) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xd4d else 0xcd9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xd4d else 0xcd9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cd7) (jcc_rel8_effect_step 0x100000cd7 4 0x74) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cd7) (jcc_rel8_effect_exact 0x100000cd7 4 0x74) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xd4d else pcAt 0xcd9) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xcd9 (h : Cursor stringCode origin s 0xcd9) :
    ∃ t, Cursor stringCode origin t 0xcdb ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcdb
    (xor_r32_r32_effect_step 0x100000cd9 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000cd9 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xcdb [DataModel σ] (h : Cursor stringCode origin s 0xcdb) (rd : DataReadable s (gpr s 9 + 0) 1) :
    ∃ t, Cursor stringCode origin t 0xcdf ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 9 + 0) 8 == 117) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcdf
    (cmp_m8_imm8_rex_effect_step_data 0x100000cdb 0x41 (by decide) (.base 9 .none) (by decide) (by decide) (by decide) 0x75)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000cdb 0x41 (by decide) (.base 9 .none) (by decide) (by decide) (by decide) 0x75)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 9 + 0) 8) 117 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xcdf [DataModel σ] (h : Cursor stringCode origin s 0xcdf) :
    ∃ t, Cursor stringCode origin t (if cond s 5 then 0xd5b else 0xce1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xd5b else 0xce1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000cdf) (jcc_rel8_effect_step 0x100000cdf 5 0x7a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000cdf) (jcc_rel8_effect_exact 0x100000cdf 5 0x7a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xd5b else pcAt 0xce1) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xce1 [DataModel σ] (h : Binary.Site stringCode s 0xce1)
    (w : DataWritable s (gpr s 5 + (-68#64)) 4) :
    ∃ t, PutBlock s t 0xce4 (gpr s 5 + (-68#64)) (dword s 0) := by
  refine ToolsTrace.putBlock (n := 32) h 0xce4 w (dword s 0)
    (mov_m32_r32_low_effect_step_data 0x100000ce1 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100000ce1 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32LowEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32LowEffect]) rfl)

private theorem xce4 [DataModel σ] (h : Binary.Site stringCode s 0xce4)
    (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, PutBlock s t 0xce8 (gpr s 5 + (-64#64)) (gpr s 6) := by
  refine ToolsTrace.putBlock (n := 64) h 0xce8 w (gpr s 6)
    (mov_m64_r64_effect_step_data 0x100000ce4 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000ce4 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xce8 (h : Cursor stringCode origin s 0xce8) :
    ∃ t, Cursor stringCode origin t 0xcec ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 + 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcec
    (add_r64_imm8_effect_step 0x100000ce8 0x49 0xc0 0x2 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000ce8 0x49 0xc0 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem xcec [DataModel σ] (h : Binary.Site stringCode s 0xcec)
    (w : DataWritable s (gpr s 7 + 0) 8) :
    ∃ t, PutBlock s t 0xcef (gpr s 7 + 0) (gpr s 8) := by
  refine ToolsTrace.putBlock (n := 64) h 0xcef w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x100000cec 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000cec 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xcef [DataModel σ] (h : Binary.Site stringCode s 0xcef)
    (w : DataWritable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, PutBlock s t 0xcf3 (gpr s 5 + (-56#64)) (gpr s 7) := by
  refine ToolsTrace.putBlock (n := 64) h 0xcf3 w (gpr s 7)
    (mov_m64_r64_effect_step_data 0x100000cef 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000cef 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem xcf3 (h : Cursor stringCode origin s 0xcf3) :
    ∃ t, Cursor stringCode origin t 0xcf6 ∧
      gpr t = setReg (gpr s) 12 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcf6
    (mov_r64_r64_effect_step 0x100000cf3 0x4d 0xd4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000cf3 0x4d 0xd4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem xcf6 (h : Cursor stringCode origin s 0xcf6) :
    ∃ t, Cursor stringCode origin t 0xcf9 ∧
      gpr t = setReg (gpr s) 6 (gpr s 10) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xcf9
    (mov_r64_r64_effect_step 0x100000cf6 0x4c 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000cf6 0x4c 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem xcfe (h : Cursor stringCode origin s 0xcfe) :
    ∃ t, Cursor stringCode origin t 0xd00 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd00
    (xor_r32_r32_effect_step 0x100000cfe 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000cfe 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xd00 (h : Cursor stringCode origin s 0xd00) :
    ∃ t, Cursor stringCode origin t 0xd02 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd02
    (test_r32_r32_effect_step 0x100000d00 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000d00 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xd02 [DataModel σ] (h : Cursor stringCode origin s 0xd02) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xdfc else 0xd08) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xdfc else 0xd08)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d02) (jcc_rel32_effect_step 0x100000d02 4 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d02) (jcc_rel32_effect_exact 0x100000d02 4 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xdfc else pcAt 0xd08) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd08 [DataModel σ] (h : Cursor stringCode origin s 0xd08) (rd : DataReadable s (gpr s 5 + (-44#64)) 4) :
    ∃ t, Cursor stringCode origin t 0xd0b ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 5 + (-44#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd0b
    (mov_r32_m32_low_effect_step_data 0x100000d08 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d08 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xd0b (h : Cursor stringCode origin s 0xd0b) :
    ∃ t, Cursor stringCode origin t 0xd11 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((dword s 1).toNat < 56320) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd11
    (cmp_r32_imm32_effect_step 0x100000d0b 0xf9 0xdc00 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000d0b 0xf9 0xdc00 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) 56320 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem xd11 [DataModel σ] (h : Cursor stringCode origin s 0xd11) (rd : DataReadable s (gpr s 5 + (-68#64)) 4) :
    ∃ t, Cursor stringCode origin t 0xd14 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-68#64)) 32).setWidth 64) ∧
      cond t 2 = cond s 2 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd14
    (mov_r32_m32_low_effect_step_data 0x100000d11 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100000d11 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xd14 [DataModel σ] (h : Cursor stringCode origin s 0xd14) :
    ∃ t, Cursor stringCode origin t (if cond s 2 then 0xdfc else 0xd1a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0xdfc else 0xd1a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d14) (jcc_rel32_effect_step 0x100000d14 2 0xe2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d14) (jcc_rel32_effect_exact 0x100000d14 2 0xe2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0xdfc else pcAt 0xd1a) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd1a (h : Cursor stringCode origin s 0xd1a) :
    ∃ t, Cursor stringCode origin t 0xd20 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((dword s 1).toNat ≤ 0xdfff) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd20
    (cmp_r32_imm32_effect_step 0x100000d1a 0xf9 0xdfff (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000d1a 0xf9 0xdfff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) 0xdfff := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem xd20 [DataModel σ] (h : Cursor stringCode origin s 0xd20) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Cursor stringCode origin t 0xd24 ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-64#64)) 64) ∧
      cond t 7 = cond s 7 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd24
    (mov_r64_m64_effect_step_data 0x100000d20 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000d20 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xd24 [DataModel σ] (h : Cursor stringCode origin s 0xd24) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor stringCode origin t 0xd28 ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-56#64)) 64) ∧
      cond t 7 = cond s 7 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd28
    (mov_r64_m64_effect_step_data 0x100000d24 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000d24 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 7) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xd28 (h : Cursor stringCode origin s 0xd28) :
    ∃ t, Cursor stringCode origin t 0xd2b ∧
      gpr t = setReg (gpr s) 10 (gpr s 12) ∧
      cond t 7 = cond s 7 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd2b
    (mov_r64_r64_effect_step 0x100000d28 0x4d 0xe2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000d28 0x4d 0xe2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 10) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 10,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xd2b (h : Cursor stringCode origin s 0xd2b) :
    ∃ t, Cursor stringCode origin t 0xd31 ∧
      gpr t = setReg (gpr s) 11 (224) ∧
      cond t 7 = cond s 7 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd31
    (mov_r32_imm32_rex_effect_step 0x100000d2b 0x41 0xbb (by decide) (by decide) 0xe0)
    (mov_r32_imm32_rex_effect_exact 0x100000d2b 0x41 0xbb (by decide) (by decide) 0xe0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 11) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 11,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xd31 [DataModel σ] (h : Cursor stringCode origin s 0xd31) :
    ∃ t, Cursor stringCode origin t (if cond s 7 then 0xd5b else 0xd33) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0xd5b else 0xd33)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d31) (jcc_rel8_effect_step 0x100000d31 7 0x28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d31) (jcc_rel8_effect_exact 0x100000d31 7 0x28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0xd5b else pcAt 0xd33) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd33 (h : Cursor stringCode origin s 0xd33) :
    ∃ t, Cursor stringCode origin t 0xd37 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 <<< 10).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd37
    (shl_r32_imm8_rex_effect_step 0x100000d33 0x41 0xe5 0xa (by decide) (by decide) (by decide))
    (shl_r32_imm8_rex_effect_exact 0x100000d33 0x41 0xe5 0xa (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem xd37 (h : Cursor stringCode origin s 0xd37) :
    ∃ t, Cursor stringCode origin t 0xd3a ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 + dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd3a
    (add_r32_r32_rex_effect_step 0x100000d37 0x41 0xcd (by decide) (by decide))
    (add_r32_r32_rex_effect_exact 0x100000d37 0x41 0xcd (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem xd3a (h : Cursor stringCode origin s 0xd3a) :
    ∃ t, Cursor stringCode origin t 0xd41 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 + 0xfca02400).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd41
    (add_r32_imm32_rex_effect_step 0x100000d3a 0x41 0xc5 0xfca02400 (by decide) (by decide) (by decide))
    (add_r32_imm32_rex_effect_exact 0x100000d3a 0x41 0xc5 0xfca02400 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem xd41 (h : Cursor stringCode origin s 0xd41) :
    ∃ t, Cursor stringCode origin t 0xd43 ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 1 (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd43
    (mov_r8_imm8_effect_step 0x100000d41 0xb2 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x100000d41 0xb2 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem xd43 (h : Cursor stringCode origin s 0xd43) :
    ∃ t, Cursor stringCode origin t 0xd45 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd45
    (test_r8_r8_effect_step 0x100000d43 0xd2 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000d43 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& octet s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xd45 [DataModel σ] (h : Cursor stringCode origin s 0xd45) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab2 else 0xd4b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab2 else 0xd4b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d45) (jcc_rel32_effect_step 0x100000d45 4 0xfffffd67) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d45) (jcc_rel32_effect_exact 0x100000d45 4 0xfffffd67) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab2 else pcAt 0xd4b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd4b [DataModel σ] [StackModel σ] (h : Cursor stringCode origin s 0xd4b) :
    ∃ t, Cursor stringCode origin t 0xd65 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd65
    (jmp_rel8_effect_step_data 0x100000d4b 0x18 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000d4b 0x18 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd4d (h : Cursor stringCode origin s 0xd4d) :
    ∃ t, Cursor stringCode origin t 0xd4f ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd4f
    (xor_r32_r32_effect_step 0x100000d4d 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000d4d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xd4f (h : Cursor stringCode origin s 0xd4f) :
    ∃ t, Cursor stringCode origin t 0xd51 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd51
    (xor_r32_r32_effect_step 0x100000d4f 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000d4f 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem xd51 (h : Cursor stringCode origin s 0xd51) :
    ∃ t, Cursor stringCode origin t 0xd53 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd53
    (test_r8_r8_effect_step 0x100000d51 0xd2 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000d51 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& octet s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xd53 [DataModel σ] (h : Cursor stringCode origin s 0xd53) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab2 else 0xd59) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab2 else 0xd59)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d53) (jcc_rel32_effect_step 0x100000d53 4 0xfffffd59) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d53) (jcc_rel32_effect_exact 0x100000d53 4 0xfffffd59) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab2 else pcAt 0xd59) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xd5b (h : Cursor stringCode origin s 0xd5b) :
    ∃ t, Cursor stringCode origin t 0xd5d ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd5d
    (xor_r32_r32_effect_step 0x100000d5b 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000d5b 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xd5d (h : Cursor stringCode origin s 0xd5d) :
    ∃ t, Cursor stringCode origin t 0xd5f ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xd5f
    (test_r8_r8_effect_step 0x100000d5d 0xd2 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000d5d 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& octet s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xd5f [DataModel σ] (h : Cursor stringCode origin s 0xd5f) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab2 else 0xd65) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab2 else 0xd65)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000d5f) (jcc_rel32_effect_step 0x100000d5f 4 0xfffffd4d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000d5f) (jcc_rel32_effect_exact 0x100000d5f 4 0xfffffd4d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab2 else pcAt 0xd65) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xdfc (h : Cursor stringCode origin s 0xdfc) :
    ∃ t, Cursor stringCode origin t 0xdfe ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xdfe
    (xor_r32_r32_effect_step 0x100000dfc 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000dfc 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xdfe [DataModel σ] (h : Cursor stringCode origin s 0xdfe) (rd : DataReadable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Cursor stringCode origin t 0xe02 ∧
      gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-64#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe02
    (mov_r64_m64_effect_step_data 0x100000dfe 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000dfe 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem xe02 [DataModel σ] (h : Cursor stringCode origin s 0xe02) (rd : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, Cursor stringCode origin t 0xe06 ∧
      gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + (-56#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe06
    (mov_r64_m64_effect_step_data 0x100000e02 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000e02 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem xe06 (h : Cursor stringCode origin s 0xe06) :
    ∃ t, Cursor stringCode origin t 0xe09 ∧
      gpr t = setReg (gpr s) 10 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe09
    (mov_r64_r64_effect_step 0x100000e06 0x4d 0xe2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000e06 0x4d 0xe2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem xe09 (h : Cursor stringCode origin s 0xe09) :
    ∃ t, Cursor stringCode origin t 0xe0f ∧
      gpr t = setReg (gpr s) 11 (224) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe0f
    (mov_r32_imm32_rex_effect_step 0x100000e09 0x41 0xbb (by decide) (by decide) 0xe0)
    (mov_r32_imm32_rex_effect_exact 0x100000e09 0x41 0xbb (by decide) (by decide) 0xe0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 11) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem xe0f (h : Cursor stringCode origin s 0xe0f) :
    ∃ t, Cursor stringCode origin t 0xe11 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xe11
    (test_r8_r8_effect_step 0x100000e0f 0xd2 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000e0f 0xd2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& octet s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xe11 [DataModel σ] (h : Cursor stringCode origin s 0xe11) :
    ∃ t, Cursor stringCode origin t (if cond s 4 then 0xab2 else 0xe17) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xab2 else 0xe17)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000e11) (jcc_rel32_effect_step 0x100000e11 4 0xfffffc9b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000e11) (jcc_rel32_effect_exact 0x100000e11 4 0xfffffc9b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xab2 else pcAt 0xe17) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

def savedIndex : Nat → Reg
  | 0 => 5
  | 1 => 15
  | 2 => 14
  | 3 => 13
  | 4 => 12
  | _ => 3

def slotSP (s : X86.State σ) : Nat → Word
  | 0 => stackPtr s
  | k+1 => slotSP s k - 8

def savedMemory (s : X86.State σ) : Nat → σ
  | 0 => s.external
  | k+1 => memStore (savedMemory s k) (slotSP s (k+1)) (gpr s (savedIndex k))

structure ReturnLayout [DataModel σ] (s : X86.State σ) (after : σ) : Prop where
  read : ∀ k, k < 6 → ∀ t : X86.State σ, t.external = after →
    DataReadable t (slotSP s (k+1)) 8 ∧ memLoad t.external (slotSP s (k+1)) 64 = gpr s (savedIndex k)
  top : ∀ t : X86.State σ, t.external = after →
    DataReadable t (stackPtr s) 8 ∧ memLoad t.external (stackPtr s) 64 = stackTop s
  target : (stackTop s).toNat < memoryLimit σ

structure SavedLayout [DataModel σ] (c : Region) (s : X86.State σ) : Prop extends ReturnLayout s (savedMemory s 6) where
  room : ∀ k, k < 6 → ∀ t : X86.State σ, t.external = savedMemory s k →
    DataWritable t (slotSP s (k+1)) 8
  code : ∀ k, k ≤ 6 → ∀ t : X86.State σ, t.external = savedMemory s k → CodeIn c.code t

structure Saving (c : Region) (s t : X86.State σ) (pc k : Nat) : Prop
    extends Binary.Site c t pc where
  path : Binary.LocalPath c s t
  mem : t.external = savedMemory s k
  sp : stackPtr t = slotSP s k
  keep : ∀ j, j ≠ 4 → j ≠ 5 → gpr t j = gpr s j

inductive Flow (c : Region) : X86.State σ → X86.State σ → Prop where
  | start {s t : X86.State σ} : Binary.LocalPath c s t → Flow c s t
  | join {s t u : X86.State σ} : Flow c s t → Binary.LocalPath c t u → Flow c s u
  | callee {s t u : X86.State σ} : c = stringCode → Flow c s t → Binary.LocalPath hex4Code t u → Flow c s u

omit [MemoryModel σ] in
theorem Flow.path {c : Region} (p : Flow c s t) : Walk s t := by
  induction p with
  | start p => exact p.path
  | join _ tail ih => exact ih.join tail.path
  | callee _ _ tail ih => exact ih.join tail.path

section
structure Restoring (c : Region) (s t : X86.State σ) (pc k : Nat) (after : σ) (verdict : Word) : Prop
    extends Binary.Site c t pc where
  path : Flow c s t
  mem : t.external = after
  sp : stackPtr t = slotSP s k
  saved : ∀ i, k ≤ i → i < 6 → gpr t (savedIndex i) = gpr s (savedIndex i)
  value : gpr t 0 = verdict

structure Returned (c : Region) (s t : X86.State σ) (after : σ) (verdict : Word) : Prop where
  path : Flow c s t
  rip : t.RIP = stackTop s
  ready : ReadyToStep t
  sp : stackPtr t = stackPtr s + 8
  mem : t.external = after
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  value : gpr t 0 = verdict

abbrev Rejected (c : Region) (s t : X86.State σ) := Returned c s t (savedMemory s 6) 0

variable {after : σ} {verdict : Word}
variable {c : Region} {i j k : Nat}

theorem Saving.setBP (h : Saving c s t i 1) (p : Binary.Cursor c t u j)
    (eq : gpr u = setReg (gpr t) 5 (gpr t 4)) : Saving c s u j 1 := by
  refine ⟨p.toSite,h.path.join p.route,p.mem.trans h.mem,?_,?_⟩
  · change gpr u 4 = _
    rw [eq]; exact h.sp
  · intro r h4 h5
    rw [eq,setReg,ite_eq_right h5,h.keep r h4 h5]

variable [DataModel σ]

theorem Saving.pushSlot (layout : SavedLayout c s) (h : Saving c s t i k)
    (lt : k < 6) (reg : gpr t (savedIndex k) = gpr s (savedIndex k))
    (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, Saving c s u j (k+1) ∧ gpr u 5 = gpr t 5 := by
  have ptr : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp,slotSP]
  obtain ⟨u,w⟩ := h.toSite.pushReg (by rw [ptr]; exact layout.room k lt t h.mem)
    j (savedIndex k) len step writes base bytes dest
  have mem : u.external = savedMemory s (k+1) := by rw [w.mem,ptr,reg,h.mem,savedMemory]
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,layout.code _ lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.step (.nil _)),mem,w.sp.trans ptr,?_⟩,w.keep 5 (by decide)⟩
  intro r h4 h5
  exact (w.keep r (by simpa using h4)).trans (h.keep r h4 h5)

omit [Bindings] in
private theorem savedRegs : ∀ k : Fin 6, savedIndex k.val ≠ 0 ∧ savedIndex k.val ≠ 4 ∧
    ∀ j : Fin 6, k.val < j.val → savedIndex j.val ≠ savedIndex k.val := by decide

theorem Restoring.popSlot (layout : ReturnLayout s after) (h : Restoring c s t i (k+1) after verdict)
    (lt : k < 6) (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, Restoring c s u j k after verdict := by
  obtain ⟨slot,val⟩ := layout.read k lt t h.mem
  have top : stackTop t = gpr s (savedIndex k) := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  obtain ⟨u,ready,rip,pop⟩ := h.toSite.popReg (by rw [h.sp]; exact slot)
    j (savedIndex k) len step writes base bytes dest
  have mem := pop.mem.trans h.mem
  refine ⟨u,⟨ready,rip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) pop.step (.nil _)),mem,?_,?_,?_⟩
  · rw [pop.rsp,h.sp,slotSP]
    exact BitVec.sub_add_cancel _ _
  · intro n lo hi
    by_cases eq : k = n
    · subst n; exact pop.set.trans top
    have ne : savedIndex n ≠ savedIndex k :=
      (savedRegs ⟨k,lt⟩).2.2 ⟨n,hi⟩ (by dsimp; omega)
    have sp : savedIndex n ≠ 4 := (savedRegs ⟨n,hi⟩).2.1
    exact (pop.keep _ (by simp; exact ⟨sp,ne⟩)).trans (h.saved _ (by omega) hi)
  · have nz : (0 : Reg) ≠ savedIndex k := Ne.symm (savedRegs ⟨k,lt⟩).1
    exact (pop.keep 0 (by simp; exact nz)).trans h.value

theorem Restoring.leave [StackModel σ] (layout : ReturnLayout s after)
    (h : Restoring c s t i 0 after verdict)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3])
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, Returned c s u after verdict := by
  obtain ⟨slot,val⟩ := layout.top t h.mem
  have sp : stackPtr t = stackPtr s := h.sp
  have top : stackTop t = stackTop s := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [sp,val]
  obtain ⟨u,r⟩ := ret h.toSite (by rw [sp]; exact slot) (by rw [top]; exact layout.target) base bytes
  refine ⟨u,h.path.join (.cons (by rw [Member,h.rip]; exact range) r.step (.nil _)),
    r.rip.trans top,r.ready,by rw [r.rsp,sp],r.mem.trans h.mem,?_,(r.keep 0 (by decide)).trans h.value⟩
  intro d hd
  have all : ∀ x ∈ preserved, x ≠ 4 ∧ ∃ i : Fin 6, savedIndex i.val = x := by decide
  obtain ⟨h4,l,eq⟩ := all d hd
  rw [r.keep d (by simpa using h4),← eq,h.saved _ (Nat.zero_le _) l.isLt]

end

structure TracedSaving (c : Region) (s t : X86.State σ) (pc k : Nat) : Prop
    extends Binary.Site c t pc where
  path : LocalPath c s t
  mem : t.external = savedMemory s k
  sp : stackPtr t = slotSP s k
  keep : ∀ j, j ≠ 4 → j ≠ 5 → gpr t j = gpr s j

inductive TracedFlow (c : Region) : X86.State σ → X86.State σ → Prop where
  | start {s t : X86.State σ} : LocalPath c s t → TracedFlow c s t
  | join {s t u : X86.State σ} : TracedFlow c s t → LocalPath c t u → TracedFlow c s u
  | callee {s t u : X86.State σ} : c = stringCode → TracedFlow c s t → LocalPath hex4Code t u → TracedFlow c s u

theorem TracedFlow.path {c : Region} (p : TracedFlow c s t) : Walk s t := by
  induction p with
  | start p => exact p.path
  | join _ tail ih => exact ih.join tail.path
  | callee _ _ tail ih => exact ih.join tail.path

inductive ParserRoute : X86.State σ → X86.State σ → Prop where
  | nil (s : X86.State σ) : ParserRoute s s
  | cons {s t u : X86.State σ} : s.RIP.toNat < 0x1000018d9 →
      ToolsTrace.Step s t → ParserRoute t u → ParserRoute s u

abbrev Early (c : Region) := (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018d9

section

theorem ParserRoute.join (p : ParserRoute s t) (q : ParserRoute t u) : ParserRoute s u := by
  induction p with
  | nil => exact q
  | cons bound next _ ih => exact .cons bound next (ih q)

theorem ParserRoute.path (p : ParserRoute s t) : Walk s t := by
  induction p with
  | nil => exact ⟨0,.nil _⟩
  | cons _ step _ ih => exact (walk_one step.next).join ih

theorem ParserRoute.one {i : Nat} (ip : s.RIP = pcAt i) (h : ToolsTrace.Step s t)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) : ParserRoute s t :=
  .cons (by rw [ip]; exact low) h (.nil _)

theorem ParserRoute.ofLocal {c : Region} (p : LocalPath c s t)
    (early : Early c := by decide) : ParserRoute s t := by
  induction p with
  | nil => exact .nil _
  | cons inside step _ ih => exact .cons (Nat.lt_of_lt_of_le inside.2 early) step ih

theorem ParserRoute.ofFlow {c : Region} (p : TracedFlow c s t)
    (early : Early c := by decide) : ParserRoute s t := by
  induction p with
  | start p => exact .ofLocal p early
  | join _ q ih => exact ih.join (.ofLocal q early)
  | callee _ _ q ih => exact ih.join (.ofLocal q)
end

structure TracedRestoring (c : Region) (s t : X86.State σ) (pc k : Nat) (after : σ) (verdict : Word) : Prop
    extends Binary.Site c t pc where
  path : TracedFlow c s t
  mem : t.external = after
  sp : stackPtr t = slotSP s k
  saved : ∀ i, k ≤ i → i < 6 → gpr t (savedIndex i) = gpr s (savedIndex i)
  value : gpr t 0 = verdict

structure TracedReturned (c : Region) (s t : X86.State σ) (after : σ) (verdict : Word) : Prop where
  path : ToolsTrace.Returning t.RIP (Flow c s t) (TracedFlow c s t)
  rip : t.RIP = stackTop s
  ready : ReadyToStep t
  sp : stackPtr t = stackPtr s + 8
  mem : t.external = after
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  value : gpr t 0 = verdict

abbrev TracedRejected (c : Region) (s t : X86.State σ) := TracedReturned c s t (savedMemory s 6) 0

variable {after : σ} {verdict : Word}
variable {c : Region} {i j k : Nat}

theorem TracedFlow.forget (p : TracedFlow c s t) : Flow c s t := by
  induction p with
  | start p => exact .start p.forget
  | join _ q ih => exact ih.join q.forget
  | callee eq _ q ih => exact .callee eq ih q.forget

theorem TracedReturned.forget (p : TracedReturned c s t after verdict) :
    Returned c s t after verdict :=
  ⟨p.path.forget,p.rip,p.ready,p.sp,p.mem,p.saved,p.value⟩

theorem TracedSaving.setBP (h : TracedSaving c s t i 1) (p : Cursor c t u j)
    (eq : gpr u = setReg (gpr t) 5 (gpr t 4)) : TracedSaving c s u j 1 := by
  refine ⟨p.toSite,h.path.join p.route,p.mem.trans h.mem,?_,?_⟩
  · change gpr u 4 = _
    rw [eq]; exact h.sp
  · intro r h4 h5
    rw [eq,setReg,ite_eq_right h5,h.keep r h4 h5]

variable [DataModel σ]

theorem TracedSaving.pushSlot (layout : SavedLayout c s) (h : TracedSaving c s t i k)
    (lt : k < 6) (reg : gpr t (savedIndex k) = gpr s (savedIndex k))
    (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .save := by kernel_rfl) :
    ∃ u, TracedSaving c s u j (k+1) ∧ gpr u 5 = gpr t 5 := by
  have ptr : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp,slotSP]
  obtain ⟨u,w⟩ := ToolsTrace.pushReg h.toSite (by rw [ptr]; exact layout.room k lt t h.mem)
    j (savedIndex k) len step writes base bytes dest raw flow access
  have mem : u.external = savedMemory s (k+1) := by rw [w.mem,ptr,reg,h.mem,savedMemory]
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,layout.code _ lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.trace (.nil _)),mem,w.sp.trans ptr,?_⟩,w.keep 5 (by decide)⟩
  intro r h4 h5
  exact (w.keep r (by simpa using h4)).trans (h.keep r h4 h5)

theorem TracedRestoring.popSlot (layout : ReturnLayout s after) (h : TracedRestoring c s t i (k+1) after verdict)
    (lt : k < 6) (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .take := by kernel_rfl) :
    ∃ u, TracedRestoring c s u j k after verdict := by
  obtain ⟨slot,val⟩ := layout.read k lt t h.mem
  have top : stackTop t = gpr s (savedIndex k) := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  obtain ⟨u,ready,rip,pop⟩ := ToolsTrace.popReg h.toSite (by rw [h.sp]; exact slot)
    j (savedIndex k) len step writes base bytes dest raw flow access
  have mem := pop.mem.trans h.mem
  refine ⟨u,⟨ready,rip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) pop.trace (.nil _)),mem,?_,?_,?_⟩
  · rw [pop.rsp,h.sp,slotSP]
    exact BitVec.sub_add_cancel _ _
  · intro n lo hi
    by_cases eq : k = n
    · subst n; exact pop.set.trans top
    have ne : savedIndex n ≠ savedIndex k :=
      (savedRegs ⟨k,lt⟩).2.2 ⟨n,hi⟩ (by dsimp; omega)
    have sp : savedIndex n ≠ 4 := (savedRegs ⟨n,hi⟩).2.1
    exact (pop.keep _ (by simp; exact ⟨sp,ne⟩)).trans (h.saved _ (by omega) hi)
  · have nz : (0 : Reg) ≠ savedIndex k := Ne.symm (savedRegs ⟨k,lt⟩).1
    exact (pop.keep 0 (by simp; exact nz)).trans h.value

theorem TracedRestoring.leave [StackModel σ] (layout : ReturnLayout s after)
    (h : TracedRestoring c s t i 0 after verdict)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3])
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : ToolsTrace.EncodingAt i [0xc3] := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .ret := by kernel_rfl) :
    ∃ u, TracedReturned c s u after verdict := by
  obtain ⟨slot,val⟩ := layout.top t h.mem
  have sp : stackPtr t = stackPtr s := h.sp
  have top : stackTop t = stackTop s := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [sp,val]
  obtain ⟨u,r⟩ := ToolsTrace.ret h.toSite (by rw [sp]; exact slot) (by rw [top]; exact layout.target) base bytes raw access
  have m : Member c t := by rw [Member,h.rip]; exact range
  refine ⟨u,⟨h.path.forget.join (.cons m r.step (.nil _)),
    fun zero => h.path.join (.cons m (r.trace zero) (.nil _))⟩,
    r.rip.trans top,r.ready,by rw [r.rsp,sp],r.mem.trans h.mem,?_,(r.keep 0 (by decide)).trans h.value⟩
  intro d hd
  have all : ∀ x ∈ preserved, x ≠ 4 ∧ ∃ i : Fin 6, savedIndex i.val = x := by decide
  obtain ⟨h4,l,eq⟩ := all d hd
  rw [r.keep d (by simpa using h4),← eq,h.saved _ (Nat.zero_le _) l.isLt]

private theorem strSave [StackModel σ] (layout : SavedLayout stringCode s) (start : Binary.Site stringCode s 0xa30) :
    ∃ t, TracedSaving stringCode s t 0xa3d 6 ∧ gpr t 5 = slotSP s 1 := by
  have p : TracedSaving stringCode s s 0xa30 0 := ⟨start,.nil _,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,pa,_⟩ := TracedSaving.pushSlot layout p (by decide) rfl 0xa31 1
    (push_r64_effect_step_data 0x100000a30 0x55 (by decide))
    (push_r64_effect_exact_data 0x100000a30 0x55 (by decide)) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := xa31 pa.toSite.tracked
  have p1 := pa.setBP pb gb
  obtain ⟨t2,p2,bp2⟩ := TracedSaving.pushSlot layout p1 (by decide)
    (p1.keep _ (by decide) (by decide)) 0xa36 2
    (push_r64_rex_effect_step_data 0x100000a34 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000a34 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := TracedSaving.pushSlot layout p2 (by decide)
    (p2.keep _ (by decide) (by decide)) 0xa38 2
    (push_r64_rex_effect_step_data 0x100000a36 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000a36 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := TracedSaving.pushSlot layout p3 (by decide)
    (p3.keep _ (by decide) (by decide)) 0xa3a 2
    (push_r64_rex_effect_step_data 0x100000a38 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000a38 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := TracedSaving.pushSlot layout p4 (by decide)
    (p4.keep _ (by decide) (by decide)) 0xa3c 2
    (push_r64_rex_effect_step_data 0x100000a3a 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100000a3a 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := TracedSaving.pushSlot layout p5 (by decide)
    (p5.keep _ (by decide) (by decide)) 0xa3d 1
    (push_r64_effect_step_data 0x100000a3c 0x53 (by decide))
    (push_r64_effect_exact_data 0x100000a3c 0x53 (by decide)) rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact pa.sp

private theorem strRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : TracedRestoring stringCode s t 0xe22 6 after verdict) : ∃ u, TracedReturned stringCode s u after verdict := by
  obtain ⟨t5,p5⟩ := TracedRestoring.popSlot layout p6 (by decide) 0xe23 1
    (pop_r64_effect_step_data 0x100000e22 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000e22 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := TracedRestoring.popSlot layout p5 (by decide) 0xe25 2
    (pop_r64_rex_effect_step_data 0x100000e23 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000e23 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := TracedRestoring.popSlot layout p4 (by decide) 0xe27 2
    (pop_r64_rex_effect_step_data 0x100000e25 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000e25 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := TracedRestoring.popSlot layout p3 (by decide) 0xe29 2
    (pop_r64_rex_effect_step_data 0x100000e27 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000e27 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := TracedRestoring.popSlot layout p2 (by decide) 0xe2b 2
    (pop_r64_rex_effect_step_data 0x100000e29 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000e29 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := TracedRestoring.popSlot layout p1 (by decide) 0xe2c 1
    (pop_r64_effect_step_data 0x100000e2b 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000e2b 0x5d (by decide)) rfl rfl rfl
  exact TracedRestoring.leave layout p0 rfl rfl

variable [StackModel σ]

theorem string_empty_ret_traced (layout : SavedLayout stringCode s) (h : Binary.Site stringCode s 0xa30)
    (input : ∀ t : X86.State σ, t.external = savedMemory s 6 →
      DataReadable t (gpr s 7) 8 ∧ DataReadable t (gpr s 7 + 8) 8 ∧
      memLoad t.external (gpr s 7) 64 = memLoad t.external (gpr s 7 + 8) 64) :
    ∃ t, TracedRejected stringCode s t := by
  obtain ⟨a,pa,_⟩ := strSave layout h
  obtain ⟨b,pb,gb⟩ := xa3d pa.toSite.tracked
  have ptr : gpr b 7 = gpr s 7 := by rw [gb]; exact pa.keep 7 (by decide) (by decide)
  have cur : gpr b 7 + 0 = gpr s 7 := by rw [ptr]; exact BitVec.add_zero _
  obtain ⟨d,pd,gd⟩ := xa41 pb (by rw [cur]; exact (input b (pb.mem.trans pa.mem)).1)
  obtain ⟨e,pe,ge⟩ := xa44 pd (by
    change DataReadable d (gpr d 7 + 8) 8
    rw [gd]
    change DataReadable d (gpr b 7 + 8) 8
    rw [ptr]; exact (input d (pd.mem.trans pa.mem)).2.1)
  obtain ⟨f,pf,gf,ff⟩ := xa48 pe
  obtain ⟨g,pg,gg⟩ := xa4b pf
  have same : gpr e 1 = gpr e 0 := by
    rw [ge,gd]
    change memLoad b.external (gpr b 7 + 0) 64 = memLoad d.external (gpr b 7 + 8) 64
    rw [cur,ptr,pb.mem,pd.mem]
    exact (input a pa.mem).2.2
  have stop : cond f 3 = true := by rw [ff,same]; simp
  rw [stop] at pg
  have addr : gpr g 7 + 0 = gpr s 7 := by rw [gg,gf,ge,gd]; exact cur
  obtain ⟨l,pl,gl⟩ := xa76 pg (by rw [addr]; exact (input g (pg.mem.trans pa.mem)).1)
  obtain ⟨m,pm,gm,fm⟩ := xa79 pl
  obtain ⟨n,pn,gn⟩ := xa7c pm
  have eof : cond m 4 = true := by
    rw [fm,beq_iff_eq,gl,addr,pg.mem,gg,gf]
    change memLoad a.external (gpr s 7) 64 = gpr e 0
    rw [← same,ge,gd,cur,pb.mem]; rfl
  rw [eof] at pn
  obtain ⟨u,pu,gu⟩ := xe1c pn
  obtain ⟨v,pv,gv⟩ := xe1e pu
  apply strRestore (t := v) layout.toReturnLayout
  refine ⟨pv.toSite,.start (pa.path.join pv.route),pv.mem.trans pa.mem,?_,by intro i lo hi; omega,?_⟩
  · change gpr v 4 = _
    rw [gv,gu,gn,gm,gl,gg,gf,ge,gd,gb]
    change gpr a 4 - 0x28 + 0x28 = _
    rw [BitVec.sub_add_cancel]; exact pa.sp
  · rw [gv,gu,BitVec.xor_self]; rfl

theorem string_empty_ret (layout : SavedLayout stringCode s) (h : Binary.Site stringCode s 0xa30)
    (input : ∀ t : X86.State σ, t.external = savedMemory s 6 →
      DataReadable t (gpr s 7) 8 ∧ DataReadable t (gpr s 7 + 8) 8 ∧
      memLoad t.external (gpr s 7) 64 = memLoad t.external (gpr s 7 + 8) 64) :
    ∃ t, Rejected stringCode s t := by
  obtain ⟨u,r⟩ := string_empty_ret_traced layout h input
  exact ⟨u,r.forget⟩

inductive StringWrites (s : X86.State σ) (raw : Bytes) : Nat → Bytes → σ → Prop where
  | start : StringWrites s raw 0 [] (savedMemory s 6)
  | consume {k out m} : StringWrites s raw k out m → k < raw.length →
      StringWrites s raw (k+1) out (memStore m (gpr s 7) (inputPtr s (k+1)))
  | emit {k out m} : StringWrites s raw k out m → out.length ≤ raw.length → (b : UInt8) →
      StringWrites s raw k (out ++ [b])
        (memStore m (gpr s 6 + BitVec.ofNat 64 out.length) b.toBitVec)

  | saveAx {k out m} : StringWrites s raw k out m → (n : BitVec 32) →
      StringWrites s raw k out (memStore m (slotSP s 1 + (-68#64)) n)
  | saveOut {k out m} : StringWrites s raw k out m →
      StringWrites s raw k out (memStore m (slotSP s 1 + (-64#64)) (gpr s 6 + BitVec.ofNat 64 out.length))
  | saveIn {k out m} : StringWrites s raw k out m →
      StringWrites s raw k out (memStore m (slotSP s 1 + (-56#64)) (gpr s 7))
  | nested {k out m} : StringWrites s raw k out m → (a : X86.State σ) → (xs : Bytes) →
      raw.drop k = xs → k+xs.length = raw.length →
      stackPtr a = slotSP s 6 - 0x28 - 8 → gpr a 5 = slotSP s 1 → gpr a 7 = gpr s 7 →
      gpr a 6 = slotSP s 1 + (-44#64) → a.external = memStore m (slotSP s 6 - 0x28 - 8) (pcAt 0xcfe) →
      StringWrites s raw (k + (xs.length - (hex4 xs).rest.length)) out (finalHexMemory a xs)

def spaceAddr (b : UInt8) : Word := b.toBitVec.setWidth 64 + 0x100003320

structure StringView (s t : X86.State σ) (raw : Bytes) (k : Nat) (out : Bytes) : Prop where
  code : CodeIn stringCode.code t
  cursor : DataReadable t (gpr s 7) 8
  cur : memLoad t.external (gpr s 7) 64 = inputPtr s k
  write : DataWritable t (gpr s 7) 8
  last : DataReadable t (gpr s 7 + 8) 8
  limit : memLoad t.external (gpr s 7 + 8) 64 = inputPtr s raw.length
  input : ∀ j b, raw[j]? = some b → DataReadable t (inputPtr s j) 1 ∧
    memLoad t.external (inputPtr s j) 8 = b.toBitVec
  table : ∀ b, DataReadable t (spaceAddr b) 1 ∧
    memLoad t.external (spaceAddr b) 8 = if readerSpace b then 1 else 0
  room : out.length ≤ raw.length → DataWritable t (gpr s 6 + BitVec.ofNat 64 out.length) 1
  output : ∀ j b, out[j]? = some b →
    memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec
  stack : ReturnLayout s t.external

structure StringLayout (s : X86.State σ) (raw : Bytes) : Prop extends SavedLayout stringCode s where
  bounded : (startPtr s).toNat + raw.length < 2^64
  view : ∀ {k out} {t : X86.State σ}, StringWrites s raw k out t.external → StringView s t raw k out

def pairMemory (s : X86.State σ) (m : σ) (k : Nat) (out : Bytes) (eax : BitVec 32) : σ :=
  let a := memStore m (slotSP s 1 + (-68#64)) eax
  let b := memStore a (slotSP s 1 + (-64#64)) (gpr s 6 + BitVec.ofNat 64 out.length)
  let d := memStore b (gpr s 7) (inputPtr s (k+1))
  let e := memStore d (slotSP s 1 + (-56#64)) (gpr s 7)
  memStore e (slotSP s 6 - 0x28 - 8) (pcAt 0xcfe)

structure PairFrame (s a : X86.State σ) (raw out xs : Bytes) (k : Nat)
    (m : σ) (eax : BitVec 32) : Prop where
  saved : StringWrites s raw k out m
  suffix : raw.drop (k+1) = xs
  len : k+1+xs.length = raw.length
  sp : stackPtr a = slotSP s 6 - 0x28 - 8
  bp : gpr a 5 = slotSP s 1
  src : gpr a 7 = gpr s 7
  dest : gpr a 6 = slotSP s 1 + (-44#64)
  mem : a.external = pairMemory s m k out eax

structure RestoredSlots (s t : X86.State σ) (out : Bytes) (value : Option Nat) : Prop where
  savedIn : DataReadable t (slotSP s 1 + (-56#64)) 8
  inValue : memLoad t.external (slotSP s 1 + (-56#64)) 64 = gpr s 7
  savedOut : DataReadable t (slotSP s 1 + (-64#64)) 8
  outValue : memLoad t.external (slotSP s 1 + (-64#64)) 64 = gpr s 6 + BitVec.ofNat 64 out.length
  savedAx : DataReadable t (slotSP s 1 + (-68#64)) 4
  result : ∀ v, value = some v → DataReadable t (slotSP s 1 + (-44#64)) 4 ∧
    memLoad t.external (slotSP s 1 + (-44#64)) 32 = BitVec.ofNat 32 v

structure PairLayout (s : X86.State σ) (raw : Bytes) : Prop extends StringLayout s raw where
  small : raw.length < 2^63
  slot : ∀ {k out} {t : X86.State σ}, StringWrites s raw k out t.external →
    DataWritable t (slotSP s 1 + (-68#64)) 4 ∧ DataWritable t (slotSP s 1 + (-64#64)) 8 ∧
    DataWritable t (slotSP s 1 + (-56#64)) 8 ∧ DataWritable t (slotSP s 6 - 0x28 - 8) 8
  nested : ∀ {a : X86.State σ} {k out xs m eax}, PairFrame s a raw out xs k m eax →
    CodeIn hex4Code.code a ∧ HexLayout a xs
  readBack : ∀ {a : X86.State σ} {k out xs m eax}, PairFrame s a raw out xs k m eax →
    ∀ t : X86.State σ, t.external = finalHexMemory a xs → RestoredSlots s t out (hex4 xs).written

private structure StrAt (s t : X86.State σ) (raw : Bytes) (pc k : Nat) (out : Bytes) : Prop
    extends Binary.Site stringCode t pc where
  path : TracedFlow stringCode s t
  writes : StringWrites s raw k out t.external
  sp : gpr t 4 = slotSP s 6 - 0x28
  ptr : gpr t 7 = gpr s 7
  bp : gpr t 5 = slotSP s 1

variable {raw out xs : Bytes}

omit [Bindings] translation events in
private theorem incInput (s : X86.State σ) (k : Nat) :
    inputPtr s (k+1) = inputPtr s k + 1 := by
  rw [inputPtr,inputPtr,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

omit [StackModel σ] in
private theorem inputLt (l : StringLayout s raw) (lt : k < raw.length) :
    (inputPtr s k).toNat < (inputPtr s raw.length).toNat := by
  have bound := l.bounded
  have eq (j : Nat) (h : j ≤ raw.length) : (inputPtr s j).toNat = (startPtr s).toNat + j := by
    rw [inputPtr,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [eq k (by omega),eq _ (Nat.le_refl _)]
  omega

omit [StackModel σ] [DataModel σ] in
private theorem StrAt.move (h : StrAt s t raw i k out) (p : Cursor stringCode t u j)
    (sp : gpr u 4 = gpr t 4) (ptr : gpr u 7 = gpr t 7) (bp : gpr u 5 = gpr t 5) : StrAt s u raw j k out :=
  ⟨p.toSite,h.path.join p.route,by rw [p.mem]; exact h.writes,sp.trans h.sp,ptr.trans h.ptr,bp.trans h.bp⟩

omit [StackModel σ] in
private theorem StrAt.consume (h : StrAt s t raw i k out) (l : StringLayout s raw)
    (lt : k < raw.length) {x : Word} (w : PutBlock t u j (gpr t 7 + 0) x)
    (v : x = inputPtr s (k+1))
    (range : (pcAt stringCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt stringCode.base).toNat + stringCode.bytes.length := by decide) :
    StrAt s u raw j (k+1) out := by
  have mem : StringWrites s raw (k+1) out u.external := by
    rw [w.mem,h.ptr,show gpr s 7 + 0 = gpr s 7 from BitVec.add_zero _,v]
    exact .consume h.writes lt
  exact ⟨⟨w.ready,w.rip,h.wide,(l.view mem).code⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.trace (.nil _)),mem,
    by rw [w.regs,h.sp],by rw [w.regs,h.ptr],by rw [w.regs,h.bp]⟩

private theorem strReject (l : StringLayout s raw) (a : StrAt s t raw 0xe1c k out) :
    ∃ u, TracedReturned stringCode s u t.external 0 := by
  obtain ⟨b,pb,gb⟩ := xe1c a.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xe1e pb
  apply strRestore (t := d) (l.view a.writes).stack
  refine ⟨pd.toSite,a.path.join pd.route,pd.mem,?_,by intro i lo hi; omega,?_⟩
  · change gpr d 4 = _
    rw [gd,gb]
    change gpr t 4 + 0x28 = _
    rw [a.sp,BitVec.sub_add_cancel]
  · rw [gd,gb,BitVec.xor_self]; rfl

private structure Leading (s t : X86.State σ) (raw : Bytes) (k : Nat) (pc : Nat) : Prop
    extends StrAt s t raw pc k [] where
  stop : gpr t 0 = inputPtr s raw.length
  dest : gpr t 6 = gpr s 6

private structure AtTest (s t : X86.State σ) (raw : Bytes) (k : Nat) : Prop
    extends Leading s t raw k 0xa60 where
  idx : gpr t 1 = inputPtr s k
  table : gpr t 2 = 0x100003320

private def LeadNext (s t : X86.State σ) (raw : Bytes) (k : Nat) : Prop :=
  if k < raw.length then AtTest s t raw k else Leading s t raw k 0xa76

private theorem strEnter (l : StringLayout s raw) (start : Binary.Site stringCode s 0xa30) :
    ∃ t, LeadNext s t raw 0 := by
  obtain ⟨a,pa,bp⟩ := strSave l.toSavedLayout start
  obtain ⟨b,pb,gb⟩ := xa3d pa.toSite.tracked
  have first : StrAt s b raw 0xa41 0 [] := by
    refine ⟨pb.toSite,.start (pa.path.join pb.route),?_,?_,?_,by rw [gb]; exact bp⟩
    · rw [pb.mem,pa.mem]; exact .start
    · rw [gb]; exact congrArg (· - (0x28 : Word)) pa.sp
    · rw [gb]; exact pa.keep 7 (by decide) (by decide)
  have cur : gpr b 7 + 0 = gpr s 7 := by rw [first.ptr]; exact BitVec.add_zero _
  obtain ⟨d,pd,gd⟩ := xa41 first.toSite.tracked (by rw [cur]; exact (l.view first.writes).cursor)
  have hd := first.move pd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,pe,ge⟩ := xa44 pd (by rw [hd.ptr]; exact (l.view hd.writes).last)
  obtain ⟨f,pf,gf,ff⟩ := xa48 pe
  obtain ⟨g,pg,gg⟩ := xa4b pf
  have index : gpr e 1 = inputPtr s 0 := by
    rw [ge,gd,cur,(l.view first.writes).cur]; rfl
  have finish : gpr e 0 = inputPtr s raw.length := by
    rw [ge,hd.ptr,(l.view hd.writes).limit]; rfl
  have dst : gpr e 6 = gpr s 6 := by
    rw [ge,gd,gb]; exact pa.keep 6 (by decide) (by decide)
  have branch : cond f 3 = !decide (0 < raw.length) := by
    rw [ff,index,finish]
    by_cases lt : 0 < raw.length
    · rw [decide_eq_true lt,decide_eq_true (inputLt l lt)]
    · rw [show raw.length = 0 by omega]; simp
  rw [branch] at pg
  unfold LeadNext
  split
  · rename_i pos
    rw [decide_eq_true pos] at pg
    obtain ⟨v,pv,gv⟩ := xa4d pg
    obtain ⟨w,pw,gw⟩ := xa54 pv
    refine ⟨w,⟨⟨first.move pw ?_ ?_ ?_,?_,?_⟩,?_,?_⟩⟩
    · rw [gw,gv,gg,gf,ge,gd]; rfl
    · rw [gw,gv,gg,gf,ge,gd]; rfl
    · rw [gw,gv,gg,gf,ge,gd]; rfl
    · rw [gw,gv,gg,gf]; exact finish
    · rw [gw,gv,gg,gf]; exact dst
    · rw [gw,gv,gg,gf]; exact index
    · rw [gw,gv]; rfl
  · rename_i stop
    rw [decide_eq_false stop] at pg
    exact ⟨g,first.move pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl),
      by rw [gg,gf,finish],by rw [gg,gf,dst]⟩

omit [StackModel σ] in
private theorem leadingStep {b : UInt8} (l : StringLayout s raw)
    (h : AtTest s t raw k) (lt : k < raw.length) (atByte : raw[k]? = some b) :
    ∃ u, if readerSpace b then LeadNext s u raw (k+1) else Leading s u raw k 0xa76 := by
  have addr : gpr t 1 + 0 = inputPtr s k := by rw [h.idx]; exact BitVec.add_zero _
  obtain ⟨rd,val⟩ := (l.view h.writes).input k b atByte
  obtain ⟨a,pa,ga⟩ := xa60 h.toSite.tracked (by rw [addr]; exact rd)
  rw [addr,val] at ga
  have ea : gpr a 8 + (gpr a 2 <<< (0 : Nat)) + 0 = spaceAddr b := by
    rw [ga]
    change b.toBitVec.setWidth 64 + (gpr t 2 <<< (0 : Nat)) + 0 = _
    simp [spaceAddr]
    exact h.table
  have ha := h.toStrAt.move pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨access,lookup⟩ := (l.view ha.writes).table b
  obtain ⟨d,pd,gd,fd⟩ := xa64 pa (by rw [ea]; exact access)
  obtain ⟨e,pe,ge⟩ := xa69 pd
  rw [fd,ea,lookup] at pe
  by_cases yes : readerSpace b = true
  · rw [ite_eq_left yes] at pe
    obtain ⟨f,pf,gf⟩ := xa6b pe
    have hf := h.toStrAt.move pf (by rw [gf,ge,gd,ga]; rfl) (by rw [gf,ge,gd,ga]; rfl) (by rw [gf,ge,gd,ga]; rfl)
    have ptr : gpr f 7 + 0 = gpr s 7 := by rw [hf.ptr]; exact BitVec.add_zero _
    obtain ⟨g,w⟩ := xa6e pf.toSite (by rw [ptr]; exact (l.view hf.writes).write)
    have next : gpr f 1 = inputPtr s (k+1) := by
      rw [incInput,gf,ge,gd,ga]; exact congrArg (· + 1) h.idx
    have hg := hf.consume l lt w next
    obtain ⟨v,pv,gv,fv⟩ := xa71 hg.toSite.tracked
    obtain ⟨y,py,gy⟩ := xa74 pv
    have stop : gpr g 0 = inputPtr s raw.length := by rw [w.regs,gf,ge,gd,ga]; exact h.stop
    have idx : gpr g 1 = inputPtr s (k+1) := by rw [w.regs,next]
    have branch : cond v 5 = decide (k+1 < raw.length) := by
      rw [fv,idx,stop]
      by_cases more : k+1 < raw.length
      · have ne : inputPtr s (k+1) ≠ inputPtr s raw.length :=
          fun eq => (Nat.ne_of_lt (inputLt l more)) (congrArg BitVec.toNat eq)
        simp [ne,more]
      · rw [show k+1 = raw.length by omega]; simp
    rw [branch] at py
    have dst : gpr g 6 = gpr s 6 := by rw [w.regs,gf,ge,gd,ga]; exact h.dest
    refine ⟨y,?_⟩
    rw [ite_eq_left yes,LeadNext]
    split
    · rename_i more
      rw [decide_eq_true more] at py
      refine ⟨⟨hg.move py (by rw [gy,gv]) (by rw [gy,gv]) (by rw [gy,gv]),by rw [gy,gv,stop],by rw [gy,gv,dst]⟩,
        by rw [gy,gv,idx],?_⟩
      rw [gy,gv,w.regs,gf,ge,gd,ga]; exact h.table
    · rename_i done
      rw [decide_eq_false done] at py
      exact ⟨hg.move py (by rw [gy,gv]) (by rw [gy,gv]) (by rw [gy,gv]),by rw [gy,gv,stop],by rw [gy,gv,dst]⟩
  · rw [ite_eq_right yes] at pe
    refine ⟨e,?_⟩
    rw [ite_eq_right yes]
    exact ⟨h.toStrAt.move pe (by rw [ge,gd,ga]; rfl) (by rw [ge,gd,ga]; rfl) (by rw [ge,gd,ga]; rfl),
      by rw [ge,gd,ga]; exact h.stop, by rw [ge,gd,ga]; exact h.dest⟩

omit [StackModel σ] in
private theorem leadingLoop (l : StringLayout s raw) (h : LeadNext s t raw k)
    (suffix : raw.drop k = xs) (len : k + xs.length = raw.length) :
    ∃ u j, Leading s u raw j 0xa76 ∧ raw.drop j = space xs ∧ j + (space xs).length = raw.length := by
  induction xs generalizing k t with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    rw [LeadNext,ite_eq_right (by omega)] at h
    exact ⟨t,k,h,suffix,len⟩
  | cons b xs ih =>
    rw [List.length_cons] at len
    have lt : k < raw.length := by omega
    rw [LeadNext,ite_eq_left lt] at h
    have atByte : raw[k]? = some b := by rw [← List.head?_drop,suffix]; rfl
    obtain ⟨u,go⟩ := leadingStep l h lt atByte
    rw [space,List.dropWhile_cons]
    split
    · rename_i yes
      rw [ite_eq_left yes] at go
      exact ih go (by rw [← List.drop_drop,suffix]; rfl) (by omega)
    · rename_i no
      rw [ite_eq_right no] at go
      exact ⟨u,k,go,suffix,len⟩

omit [StackModel σ] in
private theorem openingTest (l : StringLayout s raw) (h : Leading s t raw k 0xa76)
    (suffix : raw.drop k = xs) (len : k + xs.length = raw.length) :
    ∃ u, StrAt s u raw (if xs.head? = some 34 then 0xa8b else 0xe1c) k [] ∧
      gpr u 1 = inputPtr s k ∧ gpr u 6 = gpr s 6 := by
  have ptr : gpr t 7 + 0 = gpr s 7 := by rw [h.ptr]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := xa76 h.toSite.tracked (by rw [ptr]; exact (l.view h.writes).cursor)
  obtain ⟨b,pb,gb,fb⟩ := xa79 pa
  obtain ⟨d,pd,gd⟩ := xa7c pb
  rw [ptr,(l.view h.writes).cur] at ga
  have stop : cond b 4 = (inputPtr s k == inputPtr s raw.length) := by
    rw [fb,ga]; exact congrArg (inputPtr s k == ·) h.stop
  rw [stop] at pd
  cases xs with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    rw [len,beq_self_eq_true] at pd
    refine ⟨d,?_,?_,?_⟩
    · exact h.toStrAt.move pd (by rw [gd,gb,ga]; rfl) (by rw [gd,gb,ga]; rfl) (by rw [gd,gb,ga]; rfl)
    · rw [gd,gb,ga]; rfl
    · rw [gd,gb,ga]; exact h.dest
  | cons c xs =>
    rw [List.length_cons] at len
    have lt : k < raw.length := by omega
    have ne : inputPtr s k ≠ inputPtr s raw.length :=
      fun eq => (Nat.ne_of_lt (inputLt l lt)) (congrArg BitVec.toNat eq)
    rw [show (inputPtr s k == inputPtr s raw.length) = false by simp [ne]] at pd
    have hd := h.toStrAt.move pd (by rw [gd,gb,ga]; rfl) (by rw [gd,gb,ga]; rfl) (by rw [gd,gb,ga]; rfl)
    have atByte : raw[k]? = some c := by rw [← List.head?_drop,suffix]; rfl
    obtain ⟨rd,val⟩ := (l.view hd.writes).input k c atByte
    have addr : gpr d 1 + 0 = inputPtr s k := by rw [gd,gb,ga]; exact BitVec.add_zero _
    obtain ⟨e,pe,ge,fe⟩ := xa82 pd (by rw [addr]; exact rd)
    obtain ⟨f,pf,gf⟩ := xa85 pe
    rw [fe,addr,val] at pf
    have branch : (if (!(c.toBitVec == 34)) then 0xe1c else 0xa8b) =
        (if (c :: xs).head? = some 34 then 0xa8b else 0xe1c) := by
      simp only [List.head?_cons,Option.some.injEq]
      exact (show ∀ x : UInt8, (if (!(x.toBitVec == 34)) then 0xe1c else 0xa8b) =
        (if x = 34 then 0xa8b else 0xe1c) by decide) c
    rw [branch] at pf
    exact ⟨f,h.toStrAt.move pf (by rw [gf,ge,gd,gb,ga]; rfl) (by rw [gf,ge,gd,gb,ga]; rfl) (by rw [gf,ge,gd,gb,ga]; rfl),
      by rw [gf,ge,gd,gb,ga]; rfl,by rw [gf,ge,gd,gb,ga]; exact h.dest⟩

theorem string_no_quote_ret_traced (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (no : (space raw).head? ≠ some 34) :
    (string raw).result = none ∧ ∃ t, TracedReturned stringCode s t t.external 0 ∧
      StringWrites s raw (raw.length - (space raw).length) [] t.external ∧
      memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - (space raw).length) := by
  constructor
  · rw [string]
    split
    · rename_i xs eq
      rw [eq] at no
      exact (no rfl).elim
    · rfl
  obtain ⟨a,pa⟩ := strEnter l h
  obtain ⟨b,j,pb,rest,len⟩ := leadingLoop l pa (xs := raw) (by simp) (by simp)
  obtain ⟨d,pd,_,_⟩ := openingTest l pb rest len
  rw [ite_eq_right no] at pd
  obtain ⟨u,ret⟩ := strReject l pd
  have stores : StringWrites s raw (raw.length - (space raw).length) [] u.external := by
    rw [ret.mem,show raw.length - (space raw).length = j by omega]
    exact pd.writes
  exact ⟨u,by rw [ret.mem]; exact ret,stores,(l.view stores).cur⟩

theorem string_no_quote_ret (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (no : (space raw).head? ≠ some 34) :
    (string raw).result = none ∧ ∃ t, Returned stringCode s t t.external 0 ∧
      StringWrites s raw (raw.length - (space raw).length) [] t.external ∧
      memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - (space raw).length) := by
  obtain ⟨n,u,r,w⟩ := string_no_quote_ret_traced l h no
  exact ⟨n,u,r.forget,w⟩

private structure BodyAt (s t : X86.State σ) (raw : Bytes) (pc k : Nat) (out : Bytes) : Prop
    extends StrAt s t raw pc k out where
  dest : gpr t 6 = gpr s 6 + BitVec.ofNat 64 out.length
  table : gpr t 14 = 0x100003320
  mask : gpr t 15 = 0x400000000002001

omit [DataModel σ] [StackModel σ] in
private theorem BodyAt.move (h : BodyAt s t raw i k out) (p : Cursor stringCode t u j)
    (sp : gpr u 4 = gpr t 4) (ptr : gpr u 7 = gpr t 7) (bp : gpr u 5 = gpr t 5)
    (dst : gpr u 6 = gpr t 6) (tbl : gpr u 14 = gpr t 14) (msk : gpr u 15 = gpr t 15) : BodyAt s u raw j k out :=
  ⟨h.toStrAt.move p sp ptr bp,dst.trans h.dest,tbl.trans h.table,msk.trans h.mask⟩

omit [StackModel σ] in
private theorem BodyAt.emit (h : BodyAt s t raw i k out) (l : StringLayout s raw)
    (le : out.length ≤ raw.length) {x : BitVec 8} (w : PutBlock t u j (gpr t 6 + 0) x)
    (b : UInt8) (v : x = b.toBitVec)
    (range : (pcAt stringCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt stringCode.base).toNat + stringCode.bytes.length := by decide) :
    StrAt s u raw j k (out ++ [b]) := by
  have mem : StringWrites s raw k (out ++ [b]) u.external := by
    rw [w.mem,show gpr t 6 + 0 = gpr t 6 from BitVec.add_zero _,h.dest,v]
    exact .emit h.writes le b
  exact ⟨⟨w.ready,w.rip,h.wide,(l.view mem).code⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.trace (.nil _)),mem,
    by rw [w.regs,h.sp],by rw [w.regs,h.ptr],by rw [w.regs,h.bp]⟩

private theorem enterBody (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (opened : space raw = 34 :: xs) :
    ∃ t k, BodyAt s t raw 0xaba k [] ∧ raw.drop k = xs ∧ k + xs.length = raw.length := by
  obtain ⟨a,pa⟩ := strEnter l h
  obtain ⟨b,j,pb,rest,len⟩ := leadingLoop l pa (xs := raw) (by simp) (by simp)
  obtain ⟨d,pd,idx,dst⟩ := openingTest l pb rest len
  rw [opened,ite_eq_left (by rfl)] at pd
  rw [opened,List.length_cons] at len
  obtain ⟨e,pe,ge⟩ := xa8b pd.toSite.tracked
  have he := pd.move pe (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl)
  have ptr : gpr e 7 + 0 = gpr s 7 := by rw [he.ptr]; exact BitVec.add_zero _
  obtain ⟨f,w⟩ := xa8e pe.toSite (by rw [ptr]; exact (l.view he.writes).write)
  have next : gpr e 1 = inputPtr s (j+1) := by rw [incInput,ge,idx]; rfl
  have hf := he.consume l (by omega) w next
  obtain ⟨g,pg,gg⟩ := xa91 hf.toSite.tracked
  obtain ⟨v,pv,gv⟩ := xa98 pg
  obtain ⟨y,py,gy⟩ := xaa2 pv
  obtain ⟨z,pz,gz⟩ := xaa6 py
  obtain ⟨u,pu,gu⟩ := xaac pz
  refine ⟨u,j+1,⟨hf.move pu ?_ ?_ ?_,?_,?_,?_⟩,by rw [← List.drop_drop,rest,opened]; rfl,by omega⟩
  · rw [gu,gz,gy,gv,gg]; rfl
  · rw [gu,gz,gy,gv,gg]; rfl
  · rw [gu,gz,gy,gv,gg]; rfl
  · rw [gu,gz,gy,gv,gg,w.regs,ge]
    change gpr d 6 = gpr s 6 + 0
    rw [dst]; exact (BitVec.add_zero _).symm
  · rw [gu,gz,gy,gv,gg]; rfl
  · rw [gu,gz,gy,gv]; rfl

omit [StackModel σ] in
private theorem bodyCheck (l : StringLayout s raw) (h : BodyAt s t raw 0xaba k out)
    (le : k ≤ raw.length) : ∃ u, BodyAt s u raw (if k < raw.length then 0xaca else 0xe1c) k out ∧
      gpr u 2 = inputPtr s k ∧ gpr u 1 = inputPtr s raw.length := by
  have ptr : gpr t 7 + 0 = gpr s 7 := by rw [h.ptr]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := xaba h.toSite.tracked (by rw [ptr]; exact (l.view h.writes).cursor)
  have ha := h.toStrAt.move pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,pb,gb⟩ := xabd pa (by rw [ha.ptr]; exact (l.view ha.writes).last)
  obtain ⟨d,pd,gd,fd⟩ := xac1 pb
  obtain ⟨e,pe,ge⟩ := xac4 pd
  rw [ptr,(l.view h.writes).cur] at ga
  rw [ha.ptr,(l.view ha.writes).limit] at gb
  have idx : gpr b 2 = inputPtr s k := by rw [gb,ga]; rfl
  have endPtr : gpr b 1 = inputPtr s raw.length := by rw [gb]; rfl
  have branch : (if cond d 3 then 0xe1c else 0xaca) = (if k < raw.length then 0xaca else 0xe1c) := by
    rw [fd,idx,endPtr]
    by_cases lt : k < raw.length
    · rw [decide_eq_true (inputLt l lt),ite_eq_left lt]; rfl
    · rw [show k = raw.length by omega]; simp
  rw [branch] at pe
  refine ⟨e,h.move pe ?_ ?_ ?_ ?_ ?_ ?_,by rw [ge,gd,idx],by rw [ge,gd,endPtr]⟩
  all_goals rw [ge,gd,gb,ga]; rfl

omit [StackModel σ] in
private theorem bodyLoad {b : UInt8} (l : StringLayout s raw)
    (h : BodyAt s t raw 0xaca k out) (lt : k < raw.length) (atByte : raw[k]? = some b)
    (idx : gpr t 2 = inputPtr s k) (stop : gpr t 1 = inputPtr s raw.length) :
    ∃ u, BodyAt s u raw (if b = 34 then 0xadb else 0xb20) (k+1) out ∧ octet u 9 = b.toBitVec ∧
      gpr u 8 = inputPtr s (k+1) ∧ gpr u 1 = inputPtr s raw.length ∧ gpr u 2 = inputPtr s k := by
  obtain ⟨a,pa,ga⟩ := xaca h.toSite.tracked
  have ha := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have ptr : gpr a 7 + 0 = gpr s 7 := by rw [ha.ptr]; exact BitVec.add_zero _
  obtain ⟨d,w⟩ := xace pa.toSite (by rw [ptr]; exact (l.view ha.writes).write)
  have next : gpr a 8 = inputPtr s (k+1) := by rw [incInput,ga,idx]; rfl
  have hd : BodyAt s d raw 0xad1 (k+1) out :=
    ⟨ha.toStrAt.consume l lt w next,by rw [w.regs,ha.dest],by rw [w.regs,ha.table],by rw [w.regs,ha.mask]⟩
  obtain ⟨rd,val⟩ := (l.view hd.writes).input k b atByte
  have addr : gpr d 2 + 0 = inputPtr s k := by
    rw [w.regs,ga]; exact (BitVec.add_zero _).trans idx
  obtain ⟨e,pe,ge⟩ := xad1 hd.toSite.tracked (by rw [addr]; exact rd)
  obtain ⟨f,pf,gf,ff⟩ := xad5 pe
  obtain ⟨g,pg,gg⟩ := xad9 pf
  rw [addr,val] at ge
  have byte : octet e 9 = b.toBitVec := by
    rw [octet,ge]
    exact (show ∀ x : UInt8, (x.toBitVec.setWidth 64).setWidth 8 = x.toBitVec by decide) b
  rw [ff,byte] at pg
  have branch : (if (!(b.toBitVec == 34)) then 0xb20 else 0xadb) =
      (if b = 34 then 0xadb else 0xb20) :=
    (show ∀ x : UInt8, (if (!(x.toBitVec == 34)) then 0xb20 else 0xadb) =
      (if x = 34 then 0xadb else 0xb20) by decide) b
  rw [branch] at pg
  refine ⟨g,hd.move pg ?_ ?_ ?_ ?_ ?_ ?_,by rw [octet,gg,gf]; exact byte,?_,?_,?_⟩
  · rw [gg,gf,ge]; rfl
  · rw [gg,gf,ge]; rfl
  · rw [gg,gf,ge]; rfl
  · rw [gg,gf,ge]; rfl
  · rw [gg,gf,ge]; rfl
  · rw [gg,gf,ge]; rfl
  · rw [gg,gf,ge,w.regs]; exact next
  · rw [gg,gf,ge,w.regs,ga]; exact stop
  · rw [gg,gf,ge,w.regs,ga]; exact idx

omit [StackModel σ] in
private theorem bodyClass {b : UInt8} (h : BodyAt s t raw 0xb20 k out) (byte : octet t 9 = b.toBitVec) :
    ∃ u, BodyAt s u raw (if b < 32 then 0xab0 else if b = 92 then 0xb2e else 0xb78) k out ∧
      octet u 9 = b.toBitVec ∧ octet u 3 = 1 ∧
      gpr u 8 = gpr t 8 ∧ gpr u 1 = gpr t 1 ∧ gpr u 2 = gpr t 2 := by
  obtain ⟨a,pa,ga⟩ := xb20 h.toSite.tracked
  obtain ⟨d,pd,gd,fd⟩ := xb22 pa
  obtain ⟨e,pe,ge⟩ := xb26 pd
  have val : octet a 9 = b.toBitVec := by rw [octet,ga]; exact byte
  have one : octet a 3 = 1 := by
    rw [octet,ga]
    change (mergeGPR 8 1 (gpr t 3)).setWidth 8 = 1
    rw [setWidth_mergeGPR8]
  have ctrl : cond d 2 = decide (b < 32) := by
    rw [fd,val]
    exact (show ∀ x : UInt8, decide (x.toBitVec.toNat < 32) = decide (x < 32) by decide) b
  rw [ctrl] at pe
  by_cases small : b < 32
  · rw [ite_eq_left small]
    rw [decide_eq_true small] at pe
    refine ⟨e,h.move pe ?_ ?_ ?_ ?_ ?_ ?_,by rw [octet,ge,gd]; exact val,by rw [octet,ge,gd]; exact one,?_,?_,?_⟩
    all_goals rw [ge,gd,ga]; rfl
  rw [ite_eq_right small]
  rw [decide_eq_false small] at pe
  obtain ⟨f,pf,gf,ff⟩ := xb28 pe
  obtain ⟨g,pg,gg⟩ := xb2c pf
  have value : octet e 9 = b.toBitVec := by rw [octet,ge,gd]; exact val
  rw [ff,value] at pg
  have branch : (if (!(b.toBitVec == 92)) then 0xb78 else 0xb2e) =
      (if b = 92 then 0xb2e else 0xb78) :=
    (show ∀ x : UInt8, (if (!(x.toBitVec == 92)) then 0xb78 else 0xb2e) =
      (if x = 92 then 0xb2e else 0xb78) by decide) b
  rw [branch] at pg
  refine ⟨g,h.move pg ?_ ?_ ?_ ?_ ?_ ?_,by rw [octet,gg,gf]; exact value,
    by rw [octet,gg,gf,ge,gd]; exact one,?_,?_,?_⟩
  all_goals rw [gg,gf,ge,gd,ga]; rfl

private theorem exitBody (l : StringLayout s raw) (a : StrAt s t raw 0xab2 k out)
    (bl : octet t 3 = 1) (result : gpr t 0 = verdict) :
    ∃ u, TracedReturned stringCode s u t.external verdict := by
  obtain ⟨b,pb,gb,fb⟩ := xab2 a.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xab4 pb
  rw [fb,bl] at pd
  obtain ⟨e,pe,ge⟩ := xe1e pd
  apply strRestore (t := e) (l.view a.writes).stack
  refine ⟨pe.toSite,a.path.join pe.route,pe.mem,?_,by intro i lo hi; omega,?_⟩
  · change gpr e 4 = _
    rw [ge,gd,gb,a.sp]
    exact BitVec.sub_add_cancel _ _
  · rw [ge,gd,gb]; exact result

private theorem controlReject (l : StringLayout s raw) (a : StrAt s t raw 0xab0 k out)
    (bl : octet t 3 = 1) : ∃ u, TracedReturned stringCode s u t.external 0 := by
  obtain ⟨b,pb,gb⟩ := xab0 a.toSite.tracked
  have hb := a.move pb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  have one : octet b 3 = 1 := by rw [octet,gb]; exact bl
  have zero : gpr b 0 = 0 := by rw [gb,BitVec.xor_self]; rfl
  have ret := exitBody l hb one zero
  rw [pb.mem] at ret
  exact ret

private theorem copyByte {b : UInt8} (l : StringLayout s raw)
    (h : BodyAt s t raw 0xb78 k out) (le : out.length ≤ raw.length) (byte : octet t 9 = b.toBitVec) :
    ∃ u, BodyAt s u raw 0xaba k (out ++ [b]) := by
  have ptr : gpr t 6 + 0 = gpr s 6 + BitVec.ofNat 64 out.length := (BitVec.add_zero _).trans h.dest
  obtain ⟨a,w⟩ := xb78 h.toSite (by rw [ptr]; exact (l.view h.writes).room le)
  have ha := h.emit l le w b byte
  obtain ⟨d,pd,gd⟩ := xb7b ha.toSite.tracked
  obtain ⟨e,pe,ge⟩ := xbcf pd
  obtain ⟨f,pf,gf⟩ := xbd2 pe
  obtain ⟨g,pg,gg⟩ := xbd4 pf
  obtain ⟨v,pv,gv,fv⟩ := xab2 pg
  obtain ⟨y,py,gy⟩ := xab4 pv
  have zero : octet g 3 = 0 := by rw [octet,gg,gf,BitVec.xor_self]; rfl
  rw [fv,zero] at py
  refine ⟨y,ha.move py ?_ ?_ ?_,?_,?_,?_⟩
  · rw [gy,gv,gg,gf,ge,gd]; rfl
  · rw [gy,gv,gg,gf,ge,gd]; rfl
  · rw [gy,gv,gg,gf,ge,gd]; rfl
  · rw [gy,gv,gg,gf,ge,gd,w.regs,h.dest,List.length_append,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  · rw [gy,gv,gg,gf,ge,gd,w.regs]; exact h.table
  · rw [gy,gv,gg,gf,ge,gd,w.regs]; exact h.mask

private structure Closing (s t : X86.State σ) (raw out : Bytes) (k pc : Nat) : Prop
    extends StrAt s t raw pc k out where
  ok : gpr t 0 = 1
  done : octet t 3 = 1

private structure AtTail (s t : X86.State σ) (raw out : Bytes) (k : Nat) : Prop
    extends Closing s t raw out k 0xb00 where
  idx : gpr t 1 = inputPtr s k
  stop : gpr t 2 = inputPtr s raw.length
  table : gpr t 14 = 0x100003320

private def TailNext (s t : X86.State σ) (raw out : Bytes) (k : Nat) : Prop :=
  if k < raw.length then AtTail s t raw out k else Closing s t raw out k 0xab2

omit [StackModel σ] in
private theorem closeQuote (l : StringLayout s raw) (h : BodyAt s t raw 0xadb k out)
    (le : out.length ≤ raw.length) (valid : k ≤ raw.length) :
    ∃ u, TailNext s u raw (out ++ [0]) k := by
  have ptr : gpr t 6 + 0 = gpr s 6 + BitVec.ofNat 64 out.length := (BitVec.add_zero _).trans h.dest
  obtain ⟨a,w⟩ := xadb h.toSite (by rw [ptr]; exact (l.view h.writes).room le)
  have ha := h.emit l le w 0 rfl
  have cur : gpr a 7 + 0 = gpr s 7 := (BitVec.add_zero _).trans ha.ptr
  obtain ⟨b,pb,gb⟩ := xade ha.toSite.tracked (by rw [cur]; exact (l.view ha.writes).cursor)
  have hb := ha.move pb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨d,pd,gd⟩ := xae1 pb (by rw [hb.ptr]; exact (l.view hb.writes).last)
  obtain ⟨e,pe,ge⟩ := xae5 pd
  obtain ⟨f,pf,gf⟩ := xae7 pe
  obtain ⟨g,pg,gg,fg⟩ := xaec pf
  obtain ⟨v,pv,gv⟩ := xaef pg
  rw [cur,(l.view ha.writes).cur] at gb
  rw [hb.ptr,(l.view hb.writes).limit] at gd
  have idx : gpr f 1 = inputPtr s k := by rw [gf,ge,gd,gb]; rfl
  have stop : gpr f 2 = inputPtr s raw.length := by rw [gf,ge,gd]; rfl
  have done : octet f 3 = 1 := by
    rw [octet,gf,ge]
    change (mergeGPR 8 1 (gpr d 3)).setWidth 8 = 1
    rw [setWidth_mergeGPR8]
  rw [fg,idx,stop] at pv
  unfold TailNext
  split
  · rename_i more
    rw [decide_eq_true (inputLt l more)] at pv
    obtain ⟨y,py,gy⟩ := xaf1 pv
    refine ⟨y,⟨⟨ha.move py ?_ ?_ ?_,?_,by rw [octet,gy,gv,gg]; exact done⟩,
      by rw [gy,gv,gg,idx],by rw [gy,gv,gg,stop],?_⟩⟩
    · rw [gy,gv,gg,gf,ge,gd,gb]; rfl
    · rw [gy,gv,gg,gf,ge,gd,gb]; rfl
    · rw [gy,gv,gg,gf,ge,gd,gb]; rfl
    · rw [gy,gv,gg,gf]; rfl
    · rw [gy,gv,gg,gf,ge,gd,gb,w.regs]; exact h.table
  · rename_i no
    rw [show k = raw.length by omega,decide_eq_false (Nat.lt_irrefl _)] at pv
    refine ⟨v,ha.move pv ?_ ?_ ?_,by rw [gv,gg,gf]; rfl,by rw [octet,gv,gg]; exact done⟩
    all_goals rw [gv,gg,gf,ge,gd,gb]; rfl

private theorem trailingStep {b : UInt8} (l : StringLayout s raw)
    (h : AtTail s t raw out k) (lt : k < raw.length) (atByte : raw[k]? = some b) :
    ∃ u, if readerSpace b then TailNext s u raw out (k+1) else Closing s u raw out k 0xab2 := by
  have addr : gpr t 1 + 0 = inputPtr s k := by rw [h.idx]; exact BitVec.add_zero _
  obtain ⟨rd,val⟩ := (l.view h.writes).input k b atByte
  obtain ⟨a,pa,ga⟩ := xb00 h.toSite.tracked (by rw [addr]; exact rd)
  rw [addr,val] at ga
  have ea : gpr a 8 + (gpr a 14 <<< (0 : Nat)) + 0 = spaceAddr b := by
    rw [ga]
    change b.toBitVec.setWidth 64 + (gpr t 14 <<< (0 : Nat)) + 0 = _
    simp [spaceAddr]
    exact h.table
  have ha := h.toStrAt.move pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨access,lookup⟩ := (l.view ha.writes).table b
  obtain ⟨d,pd,gd,fd⟩ := xb04 pa (by rw [ea]; exact access)
  obtain ⟨e,pe,ge⟩ := xb09 pd
  rw [fd,ea,lookup] at pe
  by_cases yes : readerSpace b = true
  · rw [ite_eq_left yes] at pe
    obtain ⟨f,pf,gf⟩ := xb0b pe
    have hf := h.toStrAt.move pf (by rw [gf,ge,gd,ga]; rfl) (by rw [gf,ge,gd,ga]; rfl) (by rw [gf,ge,gd,ga]; rfl)
    have ptr : gpr f 7 + 0 = gpr s 7 := by rw [hf.ptr]; exact BitVec.add_zero _
    obtain ⟨g,w⟩ := xb0e pf.toSite (by rw [ptr]; exact (l.view hf.writes).write)
    have next : gpr f 1 = inputPtr s (k+1) := by
      rw [incInput,gf,ge,gd,ga]; exact congrArg (· + 1) h.idx
    have hg := hf.consume l lt w next
    obtain ⟨v,pv,gv,fv⟩ := xb11 hg.toSite.tracked
    obtain ⟨y,py,gy⟩ := xb14 pv
    have stop : gpr g 2 = inputPtr s raw.length := by rw [w.regs,gf,ge,gd,ga]; exact h.stop
    have idx : gpr g 1 = inputPtr s (k+1) := by rw [w.regs,next]
    have branch : cond v 5 = decide (k+1 < raw.length) := by
      rw [fv,idx,stop]
      by_cases more : k+1 < raw.length
      · have ne : inputPtr s (k+1) ≠ inputPtr s raw.length :=
          fun eq => (Nat.ne_of_lt (inputLt l more)) (congrArg BitVec.toNat eq)
        simp [ne,more]
      · rw [show k+1 = raw.length by omega]; simp
    rw [branch] at py
    have ok : gpr g 0 = 1 := by rw [w.regs,gf,ge,gd,ga]; exact h.ok
    have done : octet g 3 = 1 := by rw [octet,w.regs,gf,ge,gd,ga]; exact h.done
    simp only [ite_eq_left yes,TailNext]
    by_cases more : k+1 < raw.length
    · rw [decide_eq_true more] at py
      simp only [ite_eq_left more]
      refine ⟨y,⟨⟨hg.move py (by rw [gy,gv]) (by rw [gy,gv]) (by rw [gy,gv]),by rw [gy,gv,ok],
        by rw [octet,gy,gv]; exact done⟩,by rw [gy,gv,idx],by rw [gy,gv,stop],?_⟩⟩
      rw [gy,gv,w.regs,gf,ge,gd,ga]; exact h.table
    · rw [decide_eq_false more] at py
      simp only [ite_eq_right more]
      obtain ⟨z,pz,gz⟩ := xb16 py
      exact ⟨z,hg.move pz (by rw [gz,gy,gv]) (by rw [gz,gy,gv]) (by rw [gz,gy,gv]),by rw [gz,gy,gv,ok],
        by rw [octet,gz,gy,gv]; exact done⟩
  · rw [ite_eq_right yes] at pe
    refine ⟨e,?_⟩
    rw [ite_eq_right yes]
    exact ⟨h.toStrAt.move pe (by rw [ge,gd,ga]; rfl) (by rw [ge,gd,ga]; rfl) (by rw [ge,gd,ga]; rfl),
      by rw [ge,gd,ga]; exact h.ok, by rw [octet,ge,gd,ga]; exact h.done⟩

private theorem trailingLoop (l : StringLayout s raw) (h : TailNext s t raw out k)
    (suffix : raw.drop k = xs) (len : k + xs.length = raw.length) :
    ∃ u j, Closing s u raw out j 0xab2 ∧ raw.drop j = space xs ∧ j + (space xs).length = raw.length := by
  induction xs generalizing k t with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    rw [TailNext,ite_eq_right (by omega)] at h
    exact ⟨t,k,h,suffix,len⟩
  | cons b xs ih =>
    rw [List.length_cons] at len
    have lt : k < raw.length := by omega
    rw [TailNext,ite_eq_left lt] at h
    have atByte : raw[k]? = some b := by rw [← List.head?_drop,suffix]; rfl
    obtain ⟨u,go⟩ := trailingStep l h lt atByte
    rw [space,List.dropWhile_cons]
    split
    · rename_i yes
      rw [ite_eq_left yes] at go
      exact ih go (by rw [← List.drop_drop,suffix]; rfl) (by omega)
    · rename_i no
      rw [ite_eq_right no] at go
      exact ⟨u,k,go,suffix,len⟩

structure StringReturn (s t : X86.State σ) (raw : Bytes) (r : StringRun) : Prop where
  returned : Returned stringCode s t t.external (if r.success then 1 else 0)
  writes : StringWrites s raw (raw.length - r.rest.length) r.stores t.external
  rest : raw.drop (raw.length - r.rest.length) = r.rest
  cursor : memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - r.rest.length)
  output : ∀ j b, r.stores[j]? = some b →
    memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec

structure TracedStringReturn (s t : X86.State σ) (raw : Bytes) (r : StringRun) : Prop where
  returned : TracedReturned stringCode s t t.external (if r.success then 1 else 0)
  writes : StringWrites s raw (raw.length - r.rest.length) r.stores t.external
  rest : raw.drop (raw.length - r.rest.length) = r.rest
  cursor : memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - r.rest.length)
  output : ∀ j b, r.stores[j]? = some b →
    memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec

omit [DataModel σ] [StackModel σ] in
theorem TracedStringReturn.forget {r : StringRun} (p : TracedStringReturn s t raw r) :
    StringReturn s t raw r :=
  ⟨p.returned.forget,p.writes,p.rest,p.cursor,p.output⟩

omit [StackModel σ] in
private theorem completeString {r : StringRun} {m : σ} (l : StringLayout s raw)
    (ret : TracedReturned stringCode s t m (if r.success then 1 else 0))
    (w : StringWrites s raw k r.stores m)
    (suffix : raw.drop k = r.rest) (len : k + r.rest.length = raw.length) :
    TracedStringReturn s t raw r := by
  have diff : raw.length - r.rest.length = k := by omega
  have writes : StringWrites s raw k r.stores t.external := ret.mem.symm ▸ w
  exact ⟨by rw [ret.mem]; exact ret,by rw [diff]; exact writes,by rw [diff]; exact suffix,
    by rw [diff]; exact (l.view writes).cur,(l.view writes).output⟩

def InvalidUnit (xs : Bytes) : Prop :=
  ∀ v, (hex4 xs).written = some v → v = 0 ∨ (0xdc00 ≤ v ∧ v ≤ 0xdfff)

def NoUnicode : Bytes → Prop
  | [] => True
  | [92] => True
  | 92 :: b :: rest => b ≠ 117 ∧ NoUnicode rest
  | b :: tail => b ≠ 34 → ¬b < 32 → NoUnicode tail

def escapeByte (b : UInt8) : Option UInt8 :=
  if b ≤ 101 then
    if b = 34 ∨ b = 47 ∨ b = 92 then some b
    else if b = 98 then some 8 else none
  else if b ≤ 113 then
    if b = 102 then some 12 else if b = 110 then some 10 else none
  else if b = 114 then some 13 else if b = 116 then some 9 else none

omit [Bindings] in
theorem escapeByte_eq (b : UInt8) (xs : Bytes) (simple : b ≠ 117) :
    escape (b :: xs) = (escapeByte b).map (fun x => ([x],xs)) := by
  have valid : ∀ c : UInt8, escapeByte c = (match c with
      | 34 => some 34 | 47 => some 47 | 92 => some 92 | 98 => some 8
      | 102 => some 12 | 110 => some 10 | 114 => some 13 | 116 => some 9 | _ => none) := by decide
  rw [valid]
  split <;> first | rfl | skip
  unfold escape
  split <;> first | rfl | (rename_i eq; cases eq; contradiction)

private def Dispatch (s t : X86.State σ) (raw out : Bytes) (k : Nat) : Option UInt8 → Prop
  | none => StrAt s t raw 0xab0 k out ∧ octet t 3 = 1
  | some v => BodyAt s t raw 0xbcc k out ∧ octet t 13 = v.toBitVec

private def shifted (b : UInt8) : Word :=
  ((b.toBitVec.setWidth 64 + (-34#64)).setWidth 32).setWidth 64

omit [Bindings] in
private theorem escChecks : ∀ b : UInt8,
    (condHolds 14 (cmpSpec ((b.toBitVec.setWidth 64).setWidth 32) 101) = decide (b ≤ 101)) ∧
    (condHolds 14 (cmpSpec ((b.toBitVec.setWidth 64).setWidth 32) 113) = decide (b ≤ 113)) ∧
    (((shifted b).setWidth 32).toNat ≤ 58 ↔ 34 ≤ b ∧ b ≤ 92) ∧
    ((34 ≤ b ∧ b ≤ 92) → (0x400000000002001 : Word).getLsbD (bitOffset (shifted b)) =
      decide (b = 34 ∨ b = 47 ∨ b = 92)) := by decide

omit [Bindings] in
private theorem eqEsc : ∀ b n : UInt8, ((b.toBitVec.setWidth 64).setWidth 32 ==
    (n.toBitVec.setWidth 32)) = decide (b = n) := by
  intro b n
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have q := congrArg (BitVec.setWidth 8) h
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),BitVec.setWidth_eq] at q
    exact UInt8.toBitVec_inj.mp q
  · intro h; rw [h]

omit [StackModel σ] in
private theorem slashEOF (h : BodyAt s t raw 0xb2e k out) (idx : gpr t 8 = inputPtr s k)
    (stop : gpr t 1 = inputPtr s raw.length) (l : StringLayout s raw) (le : k ≤ raw.length) :
    ∃ u, BodyAt s u raw (if k < raw.length then 0xb37 else 0xab0) k out ∧ gpr u = gpr t := by
  obtain ⟨a,pa,ga,fa⟩ := xb2e h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb31 pa
  have branch : (if cond a 4 then 0xab0 else 0xb37) = (if k < raw.length then 0xb37 else 0xab0) := by
    rw [fa,idx,stop]
    by_cases lt : k < raw.length
    · have ne : inputPtr s k ≠ inputPtr s raw.length :=
        fun eq => (Nat.ne_of_lt (inputLt l lt)) (congrArg BitVec.toNat eq)
      simp [lt,ne]
    · rw [show k = raw.length by omega]; simp
  rw [branch] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,gd.trans ga⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem slashLoad {c : UInt8} (l : StringLayout s raw) (h : BodyAt s t raw 0xb37 (k+1) out)
    (lt : k+1 < raw.length) (atByte : raw[k+1]? = some c)
    (idx : gpr t 2 = inputPtr s k) (one : octet t 3 = 1) :
    ∃ u, BodyAt s u raw 0xb43 (k+2) out ∧ gpr u 13 = c.toBitVec.setWidth 64 ∧ octet u 3 = 1 ∧
      gpr u 8 = inputPtr s (k+2) ∧ gpr u 1 = gpr t 1 ∧ gpr u 2 = inputPtr s k := by
  obtain ⟨a,pa,ga⟩ := xb37 h.toSite.tracked
  have ha := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have ptr : gpr a 7 + 0 = gpr s 7 := (BitVec.add_zero _).trans ha.ptr
  obtain ⟨d,w⟩ := xb3b pa.toSite (by rw [ptr]; exact (l.view ha.writes).write)
  have next : gpr a 8 = inputPtr s (k+2) := by
    rw [incInput,incInput,ga,idx,BitVec.add_assoc]; rfl
  have hd : BodyAt s d raw 0xb3e (k+2) out :=
    ⟨ha.toStrAt.consume l lt w next,by rw [w.regs,ha.dest],by rw [w.regs,ha.table],by rw [w.regs,ha.mask]⟩
  obtain ⟨rd,val⟩ := (l.view hd.writes).input (k+1) c atByte
  have addr : gpr d 2 + 1 = inputPtr s (k+1) := by
    rw [incInput,w.regs,ga]; exact congrArg (· + 1) idx
  obtain ⟨e,pe,ge⟩ := xb3e hd.toSite.tracked (by rw [addr]; exact rd)
  rw [addr,val] at ge
  refine ⟨e,hd.move pe ?_ ?_ ?_ ?_ ?_ ?_,by rw [ge]; rfl,by rw [octet,ge,w.regs,ga]; exact one,
    by rw [ge,w.regs]; exact next,by rw [ge,w.regs,ga]; rfl,by rw [ge,w.regs,ga]; exact idx⟩
  all_goals rw [ge]; rfl

omit [StackModel σ] in
private theorem branchb43 {b : UInt8} (h : BodyAt s t raw 0xb43 k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b ≤ 101 then 0xb7d else 0xb49) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb43 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb47 pa
  have flag : cond a 14 = decide (b ≤ 101) := by
    rw [fa,dword,byte]; exact (escChecks b).1
  have br : (if cond a 14 then 0xb7d else 0xb49) = (if b ≤ 101 then 0xb7d else 0xb49) := by
    rw [flag]; by_cases yes : b ≤ 101 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchb49 {b : UInt8} (h : BodyAt s t raw 0xb49 k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b ≤ 113 then 0xb9e else 0xb4f) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb49 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb4d pa
  have flag : cond a 14 = decide (b ≤ 113) := by
    rw [fa,dword,byte]; exact (escChecks b).2.1
  have br : (if cond a 14 then 0xb9e else 0xb4f) = (if b ≤ 113 then 0xb9e else 0xb4f) := by
    rw [flag]; by_cases yes : b ≤ 113 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchb4f {b : UInt8} (h : BodyAt s t raw 0xb4f k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 114 then 0xbb6 else 0xb55) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb4f h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb53 pa
  have flag : cond a 4 = decide (b = 114) := by
    rw [fa,dword,byte]
    exact eqEsc b 114
  have br : (if cond a 4 then 0xbb6 else 0xb55) = (if b = 114 then 0xbb6 else 0xb55) := by
    rw [flag]; by_cases yes : b = 114 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchb55 {b : UInt8} (h : BodyAt s t raw 0xb55 k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 116 then 0xbc6 else 0xb5b) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb55 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb59 pa
  have flag : cond a 4 = decide (b = 116) := by
    rw [fa,dword,byte]
    exact eqEsc b 116
  have br : (if cond a 4 then 0xbc6 else 0xb5b) = (if b = 116 then 0xbc6 else 0xb5b) := by
    rw [flag]; by_cases yes : b = 116 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchb5b {b : UInt8} (h : BodyAt s t raw 0xb5b k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 117 then 0xb65 else 0xab0) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb5b h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb5f pa
  have flag : cond a 5 = !decide (b = 117) := by
    rw [fa,dword,byte]
    exact congrArg Bool.not (eqEsc b 117)
  have br : (if cond a 5 then 0xab0 else 0xb65) = (if b = 117 then 0xb65 else 0xab0) := by
    rw [flag]; by_cases yes : b = 117 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchb8c {b : UInt8} (h : BodyAt s t raw 0xb8c k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 98 then 0xb96 else 0xab0) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb8c h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb90 pa
  have flag : cond a 5 = !decide (b = 98) := by
    rw [fa,dword,byte]
    exact congrArg Bool.not (eqEsc b 98)
  have br : (if cond a 5 then 0xab0 else 0xb96) = (if b = 98 then 0xb96 else 0xab0) := by
    rw [flag]; by_cases yes : b = 98 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchb9e {b : UInt8} (h : BodyAt s t raw 0xb9e k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 102 then 0xbbe else 0xba4) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xb9e h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xba2 pa
  have flag : cond a 4 = decide (b = 102) := by
    rw [fa,dword,byte]
    exact eqEsc b 102
  have br : (if cond a 4 then 0xbbe else 0xba4) = (if b = 102 then 0xbbe else 0xba4) := by
    rw [flag]; by_cases yes : b = 102 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

omit [StackModel σ] in
private theorem branchba4 {b : UInt8} (h : BodyAt s t raw 0xba4 k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 110 then 0xbae else 0xab0) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga,fa⟩ := xba4 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xba8 pa
  have flag : cond a 5 = !decide (b = 110) := by
    rw [fa,dword,byte]
    exact congrArg Bool.not (eqEsc b 110)
  have br : (if cond a 5 then 0xab0 else 0xbae) = (if b = 110 then 0xbae else 0xab0) := by
    rw [flag]; by_cases yes : b = 110 <;> simp [yes]
  rw [br] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,by rw [gd,ga,byte],by rw [octet,gd,ga]; rfl⟩
  all_goals rw [gd,ga]

private theorem setb96 (h : BodyAt s t raw 0xb96 k out) :
    ∃ u, Dispatch s u raw out k (some 8) := by
  obtain ⟨a,pa,ga⟩ := xb96 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xb9c pa
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (rw [gd,ga]; rfl) | (rw [octet,gd,ga]; rfl)

private theorem setbae (h : BodyAt s t raw 0xbae k out) :
    ∃ u, Dispatch s u raw out k (some 10) := by
  obtain ⟨a,pa,ga⟩ := xbae h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xbb4 pa
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (rw [gd,ga]; rfl) | (rw [octet,gd,ga]; rfl)

private theorem setbb6 (h : BodyAt s t raw 0xbb6 k out) :
    ∃ u, Dispatch s u raw out k (some 13) := by
  obtain ⟨a,pa,ga⟩ := xbb6 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xbbc pa
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (rw [gd,ga]; rfl) | (rw [octet,gd,ga]; rfl)

private theorem setbbe (h : BodyAt s t raw 0xbbe k out) :
    ∃ u, Dispatch s u raw out k (some 12) := by
  obtain ⟨a,pa,ga⟩ := xbbe h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xbc4 pa
  refine ⟨d,h.move pd ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (rw [gd,ga]; rfl) | (rw [octet,gd,ga]; rfl)

omit [StackModel σ] [DataModel σ] in
private theorem setbc6 (h : BodyAt s t raw 0xbc6 k out) :
    ∃ u, Dispatch s u raw out k (some 9) := by
  obtain ⟨a,pa,ga⟩ := xbc6 h.toSite.tracked
  refine ⟨a,h.move pa ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals first | (rw [ga]; rfl) | (rw [octet,ga]; rfl)

private theorem copyEscaped {b : UInt8} (l : StringLayout s raw)
    (h : BodyAt s t raw 0xbcc k out) (le : out.length ≤ raw.length) (byte : octet t 13 = b.toBitVec) :
    ∃ u, BodyAt s u raw 0xaba k (out ++ [b]) := by
  have ptr : gpr t 6 + 0 = gpr s 6 + BitVec.ofNat 64 out.length := (BitVec.add_zero _).trans h.dest
  obtain ⟨a,w⟩ := xbcc h.toSite (by rw [ptr]; exact (l.view h.writes).room le)
  have ha := h.emit l le w b byte
  obtain ⟨e,pe,ge⟩ := xbcf ha.toSite.tracked
  obtain ⟨f,pf,gf⟩ := xbd2 pe
  obtain ⟨g,pg,gg⟩ := xbd4 pf
  obtain ⟨v,pv,gv,fv⟩ := xab2 pg
  obtain ⟨y,py,gy⟩ := xab4 pv
  have zero : octet g 3 = 0 := by rw [octet,gg,gf,BitVec.xor_self]; rfl
  rw [fv,zero] at py
  refine ⟨y,ha.move py ?_ ?_ ?_,?_,?_,?_⟩
  · rw [gy,gv,gg,gf,ge]; rfl
  · rw [gy,gv,gg,gf,ge]; rfl
  · rw [gy,gv,gg,gf,ge]; rfl
  · rw [gy,gv,gg,gf,ge,w.regs,h.dest,List.length_append,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  · rw [gy,gv,gg,gf,ge,w.regs]; exact h.table
  · rw [gy,gv,gg,gf,ge,w.regs]; exact h.mask

omit [StackModel σ] in
private theorem maskCheck {b : UInt8} (h : BodyAt s t raw 0xb7d k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw (if b = 34 ∨ b = 47 ∨ b = 92 then 0xbcc else 0xb8c) k out ∧
      gpr u 13 = b.toBitVec.setWidth 64 ∧ octet u 3 = octet t 3 := by
  obtain ⟨a,pa,ga⟩ := xb7d h.toSite.tracked
  obtain ⟨d,pd,gd,fd⟩ := xb81 pa
  obtain ⟨e,pe,ge⟩ := xb84 pd
  have idx : gpr a 1 = shifted b := by rw [ga,byte]; rfl
  rw [fd,dword,idx,decide_eq_decide.mpr (escChecks b).2.2.1] at pe
  by_cases range : 34 ≤ b ∧ b ≤ 92
  · rw [decide_eq_true range] at pe
    obtain ⟨f,pf,gf,ff⟩ := xb86 pe
    obtain ⟨g,pg,gg⟩ := xb8a pf
    have mask : gpr e 15 = 0x400000000002001 := by rw [ge,gd,ga]; exact h.mask
    rw [ff,mask,ge,gd,idx,(escChecks b).2.2.2 range] at pg
    simp only [decide_eq_true_eq] at pg
    refine ⟨g,h.move pg ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
    all_goals first | (rw [gg,gf,ge,gd,ga]; rfl) | (rw [gg,gf,ge,gd,ga]; exact byte) |
      (rw [octet,gg,gf,ge,gd,ga]; rfl)
  · have no : ¬(b = 34 ∨ b = 47 ∨ b = 92) := by
      rintro (rfl | rfl | rfl) <;> exact range (by decide)
    rw [decide_eq_false range] at pe
    rw [ite_eq_right no]
    refine ⟨e,h.move pe ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
    all_goals first | (rw [ge,gd,ga]; rfl) | (rw [ge,gd,ga]; exact byte) |
      (rw [octet,ge,gd,ga]; rfl)

private theorem simpleDispatch {b : UInt8} (h : BodyAt s t raw 0xb43 k out)
    (byte : gpr t 13 = b.toBitVec.setWidth 64) (one : octet t 3 = 1) (simple : b ≠ 117) :
    ∃ u, Dispatch s u raw out k (escapeByte b) := by
  obtain ⟨a,ha,ba,oa⟩ := branchb43 h byte
  rw [escapeByte]
  by_cases low : b ≤ 101
  · rw [ite_eq_left low] at ha ⊢
    obtain ⟨d,hd,bd,od⟩ := maskCheck ha ba
    by_cases bit : b = 34 ∨ b = 47 ∨ b = 92
    · rw [ite_eq_left bit] at hd ⊢
      refine ⟨d,hd,?_⟩
      rw [octet,bd]
      exact (show ∀ x : UInt8, (x.toBitVec.setWidth 64).setWidth 8 = x.toBitVec by decide) b
    rw [ite_eq_right bit] at hd ⊢
    obtain ⟨e,he,_,oe⟩ := branchb8c hd bd
    by_cases back : b = 98
    · rw [ite_eq_left back] at he ⊢
      exact setb96 he
    · rw [ite_eq_right back] at he ⊢
      exact ⟨e,he.toStrAt,by rw [oe,od,oa,one]⟩
  rw [ite_eq_right low] at ha ⊢
  obtain ⟨d,hd,bd,od⟩ := branchb49 ha ba
  by_cases mid : b ≤ 113
  · rw [ite_eq_left mid] at hd ⊢
    obtain ⟨e,he,be,oe⟩ := branchb9e hd bd
    by_cases form : b = 102
    · rw [ite_eq_left form] at he ⊢
      exact setbbe he
    rw [ite_eq_right form] at he ⊢
    obtain ⟨f,hf,_,ofl⟩ := branchba4 he be
    by_cases newline : b = 110
    · rw [ite_eq_left newline] at hf ⊢
      exact setbae hf
    rw [ite_eq_right newline] at hf ⊢
    exact ⟨f,hf.toStrAt,by rw [ofl,oe,od,oa,one]⟩
  rw [ite_eq_right mid] at hd ⊢
  obtain ⟨e,he,be,oe⟩ := branchb4f hd bd
  by_cases cr : b = 114
  · rw [ite_eq_left cr] at he ⊢
    exact setbb6 he
  rw [ite_eq_right cr] at he ⊢
  obtain ⟨f,hf,bf,ofl⟩ := branchb55 he be
  by_cases tab : b = 116
  · rw [ite_eq_left tab] at hf ⊢
    exact setbc6 hf
  rw [ite_eq_right tab] at hf ⊢
  obtain ⟨g,hg,_,og⟩ := branchb5b hf bf
  rw [ite_eq_right simple] at hg
  exact ⟨g,hg.toStrAt,by rw [og,ofl,oe,od,oa,one]⟩

private theorem inlineClassifyDigit {v : Nat} {b : UInt8} (h : Cursor stringCode origin s 0xbfc)
    (byte : gpr s 11 = b.toBitVec.setWidth 64)
    (shifted : dword s 9 = BitVec.ofNat 32 v <<< 4) :
    ∃ t, Cursor stringCode origin t (if (digitValue b).isSome then 0xc40 else 0xc62) ∧
      (∀ j, j ≠ 9 → j ≠ 12 → gpr t j = gpr s j) ∧
      (∀ d, digitValue b = some d → gpr t 9 = (BitVec.ofNat 32 (16*v+d)).setWidth 64) := by
  obtain ⟨c1,c2,c3,l1,l2,l3⟩ := leChecks b
  obtain ⟨a,pa,ga⟩ := xbfc h
  obtain ⟨c,pc,gc,fc⟩ := xc00 pa
  obtain ⟨e,pe,ge⟩ := xc04 pc
  have f1 : cond c 7 = !decide (b - 48 ≤ 9) := by
    rw [fc,octet,ga,byte]; exact c1
  rw [f1] at pe
  unfold digitValue
  by_cases one : b - 48 ≤ 9
  · rw [ite_eq_left one]
    rw [decide_eq_true one] at pe
    obtain ⟨i,pi,gi⟩ := xc06 pe
    obtain ⟨j,pj,gj⟩ := xc09 pi
    obtain ⟨t,pt,gt⟩ := xc0d pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword e 9 = BitVec.ofNat 32 v <<< 4 := by rw [dword,ge,gc,ga]; exact shifted
      have dig : dword e 11 = BitVec.ofNat 32 b.toNat := by
        rw [dword,ge,gc,ga]; change (gpr s 11).setWidth 32 = _; rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 48 (l1 one)
  rw [ite_eq_right one]
  rw [decide_eq_false one] at pe
  obtain ⟨f,pf,gf⟩ := xc0f pe
  obtain ⟨g,pg,gg,fg⟩ := xc13 pf
  obtain ⟨k,pk,gk⟩ := xc17 pg
  have f2 : cond g 7 = !decide (b - 97 ≤ 5) := by
    rw [fg,octet,gf,ge,gc,ga]
    change (!decide (((((gpr s 11 + (-97#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) = _
    rw [byte]; exact c2
  rw [f2] at pk
  by_cases two : b - 97 ≤ 5
  · rw [ite_eq_left two]
    rw [decide_eq_true two] at pk
    obtain ⟨i,pi,gi⟩ := xc19 pk
    obtain ⟨j,pj,gj⟩ := xc1c pi
    obtain ⟨t,pt,gt⟩ := xc20 pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,gk,gg,gf,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword k 9 = BitVec.ofNat 32 v <<< 4 := by rw [dword,gk,gg,gf,ge,gc,ga]; exact shifted
      have dig : dword k 11 = BitVec.ofNat 32 b.toNat := by
        rw [dword,gk,gg,gf,ge,gc,ga]; change (gpr s 11).setWidth 32 = _; rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 87 (l2 two)
  rw [ite_eq_right two]
  rw [decide_eq_false two] at pk
  obtain ⟨l,pl,gl⟩ := xc22 pk
  obtain ⟨m,pm,gm,fm⟩ := xc26 pl
  obtain ⟨n,pn,gn⟩ := xc2a pm
  have f3 : cond m 7 = !decide (b - 65 ≤ 5) := by
    rw [fm,octet,gl,gk,gg,gf,ge,gc,ga]
    change (!decide (((((gpr s 11 + (-65#64)).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 5)) = _
    rw [byte]; exact c3
  rw [f3] at pn
  by_cases three : b - 65 ≤ 5
  · rw [ite_eq_left three]
    rw [decide_eq_true three] at pn
    obtain ⟨i,pi,gi⟩ := xc2c pn
    obtain ⟨j,pj,gj⟩ := xc2f pi
    obtain ⟨t,pt,gt⟩ := xc33 pj
    refine ⟨t,pt,?_,?_⟩
    · intro r r1 r10
      rw [gt,gj,gi,gn,gm,gl,gk,gg,gf,ge,gc,ga]
      simp only [setReg,ite_eq_right r1,ite_eq_right r10]
    · intro d eq
      cases eq
      have low : dword n 9 = BitVec.ofNat 32 v <<< 4 := by
        rw [dword,gn,gm,gl,gk,gg,gf,ge,gc,ga]; exact shifted
      have dig : dword n 11 = BitVec.ofNat 32 b.toNat := by
        rw [dword,gn,gm,gl,gk,gg,gf,ge,gc,ga]
        change (gpr s 11).setWidth 32 = _
        rw [byte,widenByte]
      rw [gt,gj,dword,gi,low,dig]
      exact packDigit v b 55 (l3 three)
  · rw [ite_eq_right three]
    rw [decide_eq_false three] at pn
    refine ⟨n,pn,?_,by intro d eq; cases eq⟩
    intro r _ r10
    rw [gn,gm,gl,gk,gg,gf,ge,gc,ga]
    simp only [setReg,ite_eq_right r10]

private def inlineUnchanged (s t : X86.State σ) : Prop :=
  ∀ j, j ≠ 2 → j ≠ 9 → j ≠ 8 → j ≠ 10 → j ≠ 11 → j ≠ 12 → gpr t j = gpr s j

private theorem inlineIncrementDigit {k : Nat} (small : k < 4)
    (h : Cursor stringCode origin s 0xc40)
    (count : gpr s 10 = BitVec.ofNat 64 k) (zero : gpr s 8 = 0) :
    ∃ t, Cursor stringCode origin t (if k = 3 then 0xc6a else 0xbf0) ∧
      inlineUnchanged s t ∧ gpr t 2 = gpr s 2 + 1 ∧ gpr t 9 = gpr s 9 ∧
      gpr t 8 = (if k = 3 then 1 else 0) ∧ gpr t 10 = BitVec.ofNat 64 (k+1) := by
  obtain ⟨a,pa,ga⟩ := xc40 h
  obtain ⟨c,pc,gc,fc⟩ := xc43 pa
  obtain ⟨d,pd,gd⟩ := xc46 pc
  have pass : cond c 4 = false := by
    rw [fc,octet,ga]
    change ((mergeGPR 8 1 (gpr s 11)).setWidth 8 == 0) = false
    rw [setWidth_mergeGPR8]; rfl
  rw [pass] at pd
  obtain ⟨e,pe,ge,fe⟩ := xc48 pd
  obtain ⟨f,pf,gf,ff⟩ := xc4c pe
  obtain ⟨g,pg,gg⟩ := xc50 pf
  obtain ⟨i,pi,gi⟩ := xc54 pg
  obtain ⟨j,pj,gj⟩ := xc57 pi
  obtain ⟨l,pl,gl,fl⟩ := xc5a pj
  obtain ⟨m,pm,gm⟩ := xc5e pl
  obtain ⟨one,two,inc⟩ := countFacts ⟨k,small⟩
  have eq : gpr d 10 = BitVec.ofNat 64 k := by rw [gd,gc,ga]; exact count
  have done : cond f 3 = decide (k = 3) := by rw [ff,fe,dword,eq]; exact one
  have tmp : dword j 11 = ((((BitVec.ofNat 64 k + 1).setWidth 32).setWidth 64).setWidth 32) := by
    rw [dword,gj,gi,gg,gf,ge,eq]
    rfl
  have back : cond l 5 = !decide (k = 3) := by rw [fl,tmp]; exact two
  have keep : inlineUnchanged s m := by
    intro r h0 _ h2 h8 h9 _
    rw [gm,gl,gj,gi,gg,gf,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right h0,ite_eq_right h2,ite_eq_right h8,ite_eq_right h9]
  have addr : gpr m 2 = gpr s 2 + 1 := by rw [gm,gl,gj,gi,gg,gf,ge,gd,gc,ga]; rfl
  have value : gpr m 9 = gpr s 9 := by rw [gm,gl,gj,gi,gg,gf,ge,gd,gc,ga]; rfl
  have flag : gpr m 8 = (if k = 3 then 1 else 0) := by
    rw [gm,gl,gj,gi,gg,done,gf,ge,gd,gc,ga]
    change mergeGPR 8 (if decide (k = 3) then 1 else 0) (gpr s 8) = _
    simp only [zero,decide_eq_true_eq]
    split <;> rfl
  have count' : gpr m 10 = BitVec.ofNat 64 (k+1) := by
    rw [gm,gl,gj]
    change (dword i 11).setWidth 64 = _
    rw [dword,gi,gg,gf,ge,eq]
    exact inc
  rw [back] at pm
  by_cases last : k = 3
  · rw [decide_eq_true last] at pm
    obtain ⟨t,pt,gt⟩ := xc60 pm
    rw [ite_eq_left last]
    refine ⟨t,pt,?_,?_⟩
    · intro r r0 r1 r2 r8 r9 r10
      rw [gt,keep r r0 r1 r2 r8 r9 r10]
    · rw [gt]
      exact ⟨addr,value,flag,count'⟩
  · rw [decide_eq_false last] at pm
    rw [ite_eq_right last]
    exact ⟨m,pm,keep,addr,value,flag,count'⟩

omit [StackModel σ] in
private theorem inlineInvalidDigit (h : Cursor stringCode origin s 0xc62) (zero : gpr s 8 = 0) :
    ∃ t, Cursor stringCode origin t 0xc6a ∧ inlineUnchanged s t ∧ gpr t 8 = 0 := by
  obtain ⟨a,pa,ga⟩ := xc62 h
  obtain ⟨c,pc,gc,fc⟩ := xc65 pa
  obtain ⟨d,pd,gd⟩ := xc68 pc
  rw [BitVec.xor_self] at ga
  have done : cond c 5 = false := by rw [fc,octet,ga]; rfl
  rw [done] at pd
  refine ⟨d,pd,?_,?_⟩
  · intro r _ _ _ _ r9 _
    rw [gd,gc,ga]
    exact ite_eq_right r9
  · rw [gd,gc,ga]; exact zero

omit [Bindings] translation events [MemoryModel σ] [StackModel σ] [DataModel σ] in
private theorem inlineUnchg_trans {a b c : X86.State σ} (h : inlineUnchanged a b) (g : inlineUnchanged b c) :
    inlineUnchanged a c := fun j x y z u v w => (g j x y z u v w).trans (h j x y z u v w)

private structure AtDigit (s t : X86.State σ) (raw out : Bytes) (pc pos : Nat) : Prop
    extends BodyAt s t raw pc pos out where
  stop : gpr t 1 = inputPtr s raw.length
  one : octet t 3 = 1

private structure Reading (s t : X86.State σ) (raw out : Bytes) (base k v : Nat) : Prop
    extends AtDigit s t raw out 0xbf0 (base + k) where
  address : gpr t 2 = inputPtr s (base + k + 1)
  accum : dword t 9 = BitVec.ofNat 32 v
  zero : gpr t 8 = 0
  count : gpr t 10 = BitVec.ofNat 64 k

private structure ReadUnit (s t : X86.State σ) (raw out : Bytes) (base k : Nat) (res : Option Nat) : Prop
    extends AtDigit s t raw out 0xc6a (base + k) where
  le : k ≤ 4
  flag : gpr t 8 = if res.isSome then 1 else 0
  value : ∀ v, res = some v → k = 4 ∧ dword t 9 = BitVec.ofNat 32 v

omit [StackModel σ] [DataModel σ] in
private theorem AtDigit.later (h : AtDigit s t raw out i k) (p : Cursor stringCode t u j)
    (eq : inlineUnchanged t u) : AtDigit s u raw out j k := by
  refine ⟨h.toBodyAt.move p ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · apply eq <;> decide
  · apply eq <;> decide
  · apply eq <;> decide
  · apply eq <;> decide
  · apply eq <;> decide
  · apply eq <;> decide
  · rw [eq 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h.stop]
  · rw [octet,eq 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.one

private theorem inlineIteration {base v : Nat} {b : UInt8}
    (layout : StringLayout s raw) (h : Reading s t raw out base k v)
    (small : k < 4) (byte : raw[base+k]? = some b) :
    ∃ u, match digitValue b with
      | none => ReadUnit s u raw out base (k+1) none
      | some d => if k = 3 then ReadUnit s u raw out base (k+1) (some (16*v+d))
                  else Reading s u raw out base (k+1) (16*v+d) := by
  have ptr : gpr t 7 + 0 = gpr s 7 := (BitVec.add_zero _).trans h.ptr
  obtain ⟨a,w⟩ := xbf0 h.toSite (by rw [ptr]; exact (layout.view h.writes).write)
  have lt : base+k < raw.length := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp byte
    exact lt
  have a0 : AtDigit s a raw out 0xbf3 (base+k+1) :=
    ⟨⟨h.toStrAt.consume layout lt w h.address,by rw [w.regs,h.dest],by rw [w.regs,h.table],
      by rw [w.regs,h.mask]⟩,by rw [w.regs,h.stop],by rw [octet,w.regs]; exact h.one⟩
  obtain ⟨rd,contents⟩ := (layout.view a0.writes).input (base+k) b byte
  have address : gpr a 2 + (-1#64) = inputPtr s (base + k) := by
    rw [w.regs,h.address,incInput,BitVec.add_neg_eq_sub]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨c,pc,gc⟩ := xbf3 a0.toSite.tracked (address.symm ▸ rd)
  rw [address,contents] at gc
  obtain ⟨e,pe,ge⟩ := xbf8 pc
  have cur : dword c 9 = BitVec.ofNat 32 v := by rw [dword,gc,w.regs]; exact h.accum
  have shifted : dword e 9 = BitVec.ofNat 32 v <<< 4 := by
    rw [dword,ge,cur]
    change ((BitVec.ofNat 32 v <<< 4).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have x : gpr e 11 = b.toBitVec.setWidth 64 := by rw [ge,gc]; rfl
  obtain ⟨f,pf,kf,value⟩ := inlineClassifyDigit pe x shifted
  have preserve : inlineUnchanged a f := by
    intro j _ h1 _ _ h9 h10
    rw [kf j h1 h10,ge,gc]
    simp only [setReg,ite_eq_right h1,ite_eq_right h9]
  have zero : gpr f 8 = 0 := by rw [kf 8 (by decide) (by decide),ge,gc,w.regs]; exact h.zero
  cases dig : digitValue b with
  | none =>
    rw [dig] at pf
    obtain ⟨u,pu,ku,z⟩ := inlineInvalidDigit pf zero
    exact ⟨u,a0.later pu (inlineUnchg_trans preserve ku),small,z,by intro v eq; cases eq⟩
  | some d =>
    rw [dig] at pf
    have count : gpr f 10 = BitVec.ofNat 64 k := by
      rw [kf 10 (by decide) (by decide),ge,gc,w.regs]; exact h.count
    obtain ⟨u,pu,ku,addr,acc,flag,num⟩ := inlineIncrementDigit small pf count zero
    have step := a0.later pu (inlineUnchg_trans preserve ku)
    have result : dword u 9 = BitVec.ofNat 32 (16*v+d) := by
      rw [dword,acc,value d dig,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    refine ⟨u,?_⟩
    dsimp only
    by_cases last : k = 3
    · rw [ite_eq_left last] at step flag ⊢
      exact ⟨step,small,flag,by intro v eq; cases eq; exact ⟨by omega,result⟩⟩
    · rw [ite_eq_right last] at step flag ⊢
      refine ⟨step,?_,result,flag,num⟩
      rw [addr,kf 2 (by decide) (by decide),ge,gc,w.regs,incInput (k := base + (k + 1))]
      exact congrArg (· + 1) h.address

private theorem inlineFour {base : Nat} (layout : StringLayout s raw) (tail : raw.drop base = xs)
    (h : Reading s t raw out base 0 0) (enough : 4 ≤ xs.length) :
    ∃ u, ReadUnit s u raw out base (xs.length - (hex4 xs).rest.length) (hex4 xs).written := by
  rw [hex4,ite_eq_right (Nat.not_lt_of_ge enough)]
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a :: b :: c :: d :: rest =>
    obtain ⟨u,hu⟩ := inlineIteration layout h (by decide) (b := a) (by rw [← List.getElem?_drop,tail]; rfl)
    cases e : digitValue a with
    | none =>
      rw [e] at hu
      simp only [hexLoop,e,List.length_cons]
      exact ⟨u,by rw [show rest.length+1+1+1+1-(rest.length+1+1+1) = 1 by omega]; exact hu⟩
    | some x =>
      rw [e] at hu
      obtain ⟨v,hv⟩ := inlineIteration layout hu (by decide) (b := b) (by rw [← List.getElem?_drop,tail]; rfl)
      cases f : digitValue b with
      | none =>
        rw [f] at hv
        simp only [hexLoop,e,f,List.length_cons]
        exact ⟨v,by rw [show rest.length+1+1+1+1-(rest.length+1+1) = 2 by omega]; exact hv⟩
      | some y =>
        rw [f] at hv
        obtain ⟨w,hw⟩ := inlineIteration layout hv (by decide) (b := c) (by rw [← List.getElem?_drop,tail]; rfl)
        cases g : digitValue c with
        | none =>
          rw [g] at hw
          simp only [hexLoop,e,f,g,List.length_cons]
          exact ⟨w,by rw [show rest.length+1+1+1+1-(rest.length+1) = 3 by omega]; exact hw⟩
        | some z =>
          rw [g] at hw
          obtain ⟨q,hq⟩ := inlineIteration layout hw (by decide) (b := d) (by rw [← List.getElem?_drop,tail]; rfl)
          cases j : digitValue d <;> rw [j] at hq <;>
            simp only [hexLoop,e,f,g,j,List.length_cons] <;>
            exact ⟨q,by rw [show rest.length+1+1+1+1-rest.length = 4 by omega]; exact hq⟩

private structure UnitAt (s t : X86.State σ) (raw out : Bytes) (pos : Nat) (value : Option Nat) : Prop
    extends AtDigit s t raw out 0xc83 pos where
  flag : gpr t 2 = if value.isSome then 1 else 0
  decoded : ∀ v, value = some v →
    gpr t 13 = (BitVec.ofNat 32 v).setWidth 64 ∧ gpr t 11 = 0xe0 ∧ gpr t 10 = gpr t 5 + (-44#64)

set_option maxRecDepth 2048 in
omit [StackModel σ] [DataModel σ] in
private theorem unitDone {base : Nat} {value : Option Nat} (h : ReadUnit s t raw out base k value) :
    ∃ u, UnitAt s u raw out (base + k) value := by
  obtain ⟨a,pa,ga,fa⟩ := xc6a h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xc6e pa
  obtain ⟨d,pd,gd⟩ := xc72 pb
  obtain ⟨e,pe,ge⟩ := xc76 pd
  obtain ⟨f,pf,gf⟩ := xc79 pe
  obtain ⟨g,pg,gg⟩ := xc7d pf
  have flag : octet b 8 = if value.isSome then 1 else 0 := by
    rw [octet,gb,ga]
    change (gpr t 8).setWidth 8 = _
    rw [h.flag]; split <;> rfl
  have same (j : Reg) (a2 : j ≠ 2) (a10 : j ≠ 10) (a11 : j ≠ 11) (a13 : j ≠ 13) :
      gpr g j = gpr t j := by
    rw [gg,setReg,ite_eq_right a11,gf,setReg,ite_eq_right a10,ge,setReg,ite_eq_right a2,
      gd,setReg,ite_eq_right a2,gb,setReg,ite_eq_right a13,ga]
  have baseEq : BodyAt s g raw 0xc83 (base+k) out := by
    apply h.toBodyAt.move pg <;> apply same <;> decide
  have condBit : cond a 5 = value.isSome := by
    rw [fa,octet,h.flag]
    generalize value.isSome = x
    cases x <;> decide
  have word : gpr d 2 = if value.isSome then 1 else 0 := by
    rw [gd,flag]
    change (if value.isSome then (1 : BitVec 8) else 0).setWidth 64 = _
    split <;> rfl
  have dwordFlag : gpr e 2 = if value.isSome then 1 else 0 := by
    rw [ge]
    change (dword d 2 &&& 1).setWidth 64 = _
    rw [dword,word]
    generalize value.isSome = x
    cases x <;> decide
  refine ⟨g,⟨⟨baseEq,?_,?_⟩,?_,?_⟩⟩
  · exact (same 1 (by decide) (by decide) (by decide) (by decide)).trans h.stop
  · rw [octet,same 3 (by decide) (by decide) (by decide) (by decide)]
    exact h.one
  · rw [gg,gf]; exact dwordFlag
  · intro v eq
    have val : dword a 9 = BitVec.ofNat 32 v := by rw [dword,ga]; exact (h.value v eq).2
    have get : gpr b 13 = (BitVec.ofNat 32 v).setWidth 64 := by rw [gb,condBit,eq,val]; rfl
    refine ⟨?_,by rw [gg]; rfl,?_⟩
    · rw [gg,gf,ge,gd]; exact get
    · rw [gg,gf]; rfl

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
private theorem inputDiff (s : X86.State σ) {base n len : Nat} (size : base + n = len) :
    inputPtr s len - inputPtr s base = BitVec.ofNat 64 n := by
  rw [← size,inputPtr,inputPtr,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_comm _ (BitVec.ofNat 64 n),
    BitVec.add_sub_cancel]

private theorem inlineRead (l : StringLayout s raw) (h : AtDigit s t raw out 0xb65 (k+2))
    (small : raw.length < 2^63) (tail : raw.drop (k+2) = xs) (len : k+2+xs.length = raw.length)
    (idx : gpr t 2 = inputPtr s k) (cur : gpr t 8 = inputPtr s (k+2)) :
    ∃ u, UnitAt s u raw out (k+2 + (xs.length - (hex4 xs).rest.length)) (hex4 xs).written := by
  obtain ⟨a,pa,ga⟩ := xb65 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xb68 pa
  obtain ⟨d,pd,gd,fd⟩ := xb6b pb
  obtain ⟨e,pe,ge⟩ := xb6f pd
  have rem : gpr b 9 = BitVec.ofNat 64 xs.length := by
    rw [gb,ga,h.stop]
    change inputPtr s raw.length - gpr t 8 = _
    rw [cur,inputDiff s len]
  have count : (gpr b 9).toNat = xs.length := by
    rw [rem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have high : (gpr b 9).msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt,count]; omega
  have flag : cond d 13 = !decide (xs.length < 4) := by
    rw [fd,BitVec.toInt_eq_toNat_of_msb high,count,show (4 : BitVec 64).toInt = 4 by rfl]
    simp; omega
  rw [flag] at pe
  by_cases short : xs.length < 4
  · rw [decide_eq_true short] at pe
    obtain ⟨f,pf,gf⟩ := xb71 pe
    obtain ⟨g,pg,gg⟩ := xb73 pf
    rw [hex4_short short]
    simp only [Nat.sub_self,Nat.add_zero]
    refine ⟨g,⟨⟨h.toBodyAt.move pg ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩,?_,by intro v eq; cases eq⟩⟩
    · rw [gg,gf,ge,gd,gb,ga]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; exact h.stop
    · rw [octet,gg,gf,ge,gd,gb,ga]; exact h.one
    · rw [gg,gf,BitVec.xor_self]; rfl
  rw [decide_eq_false short] at pe
  obtain ⟨f,pf,gf⟩ := xbd9 pe
  obtain ⟨g,pg,gg⟩ := xbdd pf
  obtain ⟨v,pv,gv⟩ := xbe0 pg
  obtain ⟨y,py,gy⟩ := xbe3 pv
  obtain ⟨z,pz,gz⟩ := xbe6 py
  rw [BitVec.xor_self] at gg gv gy
  have start : Reading s z raw out (k+2) 0 0 := by
    refine ⟨⟨h.toBodyAt.move pz ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩,?_,?_,?_,?_⟩
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; rfl
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; rfl
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; rfl
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; rfl
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; rfl
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; rfl
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]; exact h.stop
    · rw [octet,gz,gy,gv,gg,gf,ge,gd,gb,ga]; exact h.one
    · rw [gz,gy,gv,gg,gf,ge,gd,gb,ga]
      change gpr t 2 + 3 = inputPtr s (k+3)
      rw [idx,inputPtr,inputPtr,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    · rw [dword,gz,gy]; rfl
    · rw [gz,gy,gv,gg]; rfl
    · rw [gz,gy,gv]; rfl
  obtain ⟨u,hu⟩ := inlineFour l tail start (by omega)
  exact unitDone hu

omit [Bindings] in
private theorem maskShift (x : BitVec 32) :
    (x &&& (0xfffffc00 : BitVec 32)) = (x >>> 10) <<< 10 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (0xfffffc00 : BitVec 32).getLsbD i = !decide (i < 10) :=
    (show ∀ j : Fin 32, (0xfffffc00 : BitVec 32).getLsbD j.val = !decide (j.val < 10)
      by decide) ⟨i,hi⟩
  rw [BitVec.getLsbD_and,mask,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases h : i < 10
  · simp [h]
  · simp [h,hi,show 10+(i-10) = i by omega]

omit [Bindings] in
theorem surrogate_checks {v : Nat} (bound : v ≤ 0xffff) :
    let word := BitVec.ofNat 32 v
    let mask := word &&& (0xfffffc00 : BitVec 32)
    (word == 0) = decide (v = 0) ∧
    (mask == 0xdc00) = decide (0xdc00 ≤ v ∧ v ≤ 0xdfff) ∧
    (!(mask == 0xd800)) = !decide (0xd800 ≤ v ∧ v ≤ 0xdbff) := by
  dsimp only
  have val : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have shift : (BitVec.ofNat 32 v &&& 0xfffffc00).toNat = (v/1024)*1024 := by
    rw [maskShift,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,val,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,?_,congrArg Bool.not ?_⟩
  all_goals
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
  · rw [val]; rfl
  · rw [shift]
    change v/1024*1024 = 56320 ↔ 56320 ≤ v ∧ v ≤ 57343
    omega
  · rw [shift]
    change v/1024*1024 = 55296 ↔ 55296 ≤ v ∧ v ≤ 56319
    omega

omit [StackModel σ] in
private theorem unicodeArm (h : BodyAt s t raw 0xb43 k out)
    (tag : gpr t 13 = (117 : UInt8).toBitVec.setWidth 64) :
    ∃ u, BodyAt s u raw 0xb65 k out ∧ gpr u = gpr t := by
  obtain ⟨a,pa,ga,fa⟩ := xb43 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xb47 pa
  have a1 : cond a 14 = false := by rw [fa,dword,tag]; decide
  rw [a1] at pb
  obtain ⟨d,pd,gd,fd⟩ := xb49 pb
  obtain ⟨e,pe,ge⟩ := xb4d pd
  have a2 : cond d 14 = false := by rw [fd,dword,gb,ga,tag]; decide
  rw [a2] at pe
  obtain ⟨f,pf,gf,ff⟩ := xb4f pe
  obtain ⟨g,pg,gg⟩ := xb53 pf
  have a3 : cond f 4 = false := by rw [ff,dword,ge,gd,gb,ga,tag]; rfl
  rw [a3] at pg
  obtain ⟨v,pv,gv,fv⟩ := xb55 pg
  obtain ⟨y,py,gy⟩ := xb59 pv
  have a4 : cond v 4 = false := by rw [fv,dword,gg,gf,ge,gd,gb,ga,tag]; rfl
  rw [a4] at py
  obtain ⟨z,pz,gz,fz⟩ := xb5b py
  obtain ⟨u,pu,gu⟩ := xb5f pz
  have a5 : cond z 5 = false := by rw [fz,dword,gy,gv,gg,gf,ge,gd,gb,ga,tag]; rfl
  rw [a5] at pu
  refine ⟨u,h.move pu ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  all_goals rw [gu,gz,gy,gv,gg,gf,ge,gd,gb,ga]

omit [Bindings] in
private theorem toWord32 {v : Nat} (le : v ≤ 0x10ffff) :
    (BitVec.ofNat 32 v).toNat = v := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

omit [Bindings] in
private theorem six (x : BitVec 32) (n : Nat) :
    ((x >>> n) &&& (63 : BitVec 32)) = BitVec.ofNat 32 (x.toNat / 2^n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  change (x.toNat / 2^n &&& (2^6 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : x.toNat / 2^n % 64 < 2^32)]

omit [Bindings] in
private theorem encodeBits : ∀ j : Fin 64,
    let x := BitVec.ofNat 32 j.val
    (j.val < 32 → ((x ||| 224).setWidth 64).setWidth 8 = (UInt8.ofNat (j.val+224)).toBitVec) ∧
    ((x ||| 128).setWidth 64).setWidth 8 = (UInt8.ofNat (j.val+128)).toBitVec ∧
    (((x ||| 64).setWidth 64).setWidth 8 ||| 128) = (UInt8.ofNat (j.val+192)).toBitVec ∧
    (((x ||| 0).setWidth 64).setWidth 8 ||| 128) = (UInt8.ofNat (j.val+128)).toBitVec ∧
    (j.val < 16 → ((x.setWidth 64).setWidth 8 ||| 240) = (UInt8.ofNat (j.val+240)).toBitVec) := by decide

private structure Encoding (s t : X86.State σ) (raw out : Bytes) (pc k v : Nat) : Prop
    extends BodyAt s t raw pc k out where
  scalar : dword t 13 = BitVec.ofNat 32 v
  headByte : dword t 11 = 0xe0

variable {v : Nat}

omit [StackModel σ] [DataModel σ] in
private theorem Encoding.next (h : Encoding s t raw out i k v) (p : Cursor stringCode t u j)
    (same : ∀ r, r ≠ 1 → r ≠ 2 → gpr u r = gpr t r) : Encoding s u raw out j k v := by
  refine ⟨h.toBodyAt.move p ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · rw [dword,same 13 (by decide) (by decide)]; exact h.scalar
  · rw [dword,same 11 (by decide) (by decide)]; exact h.headByte

omit [StackModel σ] in
private theorem Encoding.store {r : Reg} {j' : Nat} (l : StringLayout s raw)
    (h : Encoding s t raw out i k v) (room : out.length ≤ raw.length)
    (b : UInt8) (byte : octet t r = b.toBitVec)
    (store : Binary.Site stringCode t i → DataWritable t (gpr t 6 + 0) 1 →
      ∃ u, PutBlock t u j (gpr t 6 + 0) (octet t r))
    (inc : ∀ {a : X86.State σ}, Cursor stringCode a a j →
      ∃ u, Cursor stringCode a u j' ∧ gpr u = setReg (gpr a) 6 (gpr a 6 + 1))
    (range : (pcAt stringCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt stringCode.base).toNat + stringCode.bytes.length := by decide) :
    ∃ u, Encoding s u raw (out ++ [b]) j' k v := by
  have ptr : gpr t 6 + 0 = gpr s 6 + BitVec.ofNat 64 out.length := (BitVec.add_zero _).trans h.dest
  obtain ⟨a,w⟩ := store h.toSite (by rw [ptr]; exact (l.view h.writes).room room)
  have ha := h.toBodyAt.emit l room w b byte range
  obtain ⟨u,pu,gu⟩ := inc ha.toSite.tracked
  refine ⟨u,⟨⟨ha.move pu ?_ ?_ ?_,?_,?_,?_⟩,?_,?_⟩⟩
  · rw [gu]; rfl
  · rw [gu]; rfl
  · rw [gu]; rfl
  · rw [gu,w.regs,h.dest,List.length_append,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  · rw [gu,w.regs]; exact h.table
  · rw [gu,w.regs]; exact h.mask
  · rw [dword,gu,w.regs]; exact h.scalar
  · rw [dword,gu,w.regs]; exact h.headByte

omit [StackModel σ] in
private theorem encodeStart (h : Encoding s t raw out 0xd65 k v) (bound : v ≤ 0x10ffff) :
    ∃ u, Encoding s u raw out (if v < 65536 then 0xd94 else 0xd6e) k v := by
  obtain ⟨a,pa,ga,fa⟩ := xd65 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xd6c pa
  rw [fa,h.scalar,toWord32 bound] at pb
  simp only [decide_eq_true_eq] at pb
  exact ⟨b,h.next pb (by intro r _ _; rw [gb,ga])⟩

omit [StackModel σ] in
private theorem encodeFirst (l : StringLayout s raw) (h : Encoding s t raw out 0xd6e k v)
    (lo : 65536 ≤ v) (bound : v ≤ 0x10ffff) (room : out.length ≤ raw.length) :
    ∃ u, Encoding s u raw (out ++ [UInt8.ofNat (v/262144+240)]) 0xd9d k v := by
  obtain ⟨a,pa,ga⟩ := xd6e h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xd71 pa
  obtain ⟨d,pd,gd⟩ := xd74 pb
  have hd := h.next pd (by
    intro r n _
    rw [gd,gb,ga]
    simp only [setReg,ite_eq_right n])
  have va : dword a 1 = BitVec.ofNat 32 v := by
    rw [dword,ga,h.scalar]
    change ((BitVec.ofNat 32 v).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have shr : BitVec.ofNat 32 v >>> 18 = BitVec.ofNat 32 (v/262144) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,toWord32 bound,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have byte : octet d 1 = (UInt8.ofNat (v/262144+240)).toBitVec := by
    rw [octet,gd]
    change (mergeGPR 8 (octet b 1 ||| 240) (gpr b 1)).setWidth 8 = _
    rw [setWidth_mergeGPR8,octet,gb,va,shr]
    exact (encodeBits ⟨v/262144,by omega⟩).2.2.2.2 (by dsimp; omega)
  obtain ⟨e,he⟩ := hd.store l room _ byte xd77 (fun p => xd79 p)
  obtain ⟨f,pf,gf,ff⟩ := xd7c he.toSite.tracked
  obtain ⟨g,pg,gg⟩ := xd83 pf
  rw [ff,he.scalar,toWord32 bound,decide_eq_false (by omega : ¬v < 2048)] at pg
  exact ⟨g,he.next pg (by intro r _ _; rw [gg,gf])⟩

omit [Bindings] in
theorem narrow32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

omit [StackModel σ] in
private theorem encodeSecond (l : StringLayout s raw) (h : Encoding s t raw out 0xd9d k v)
    (lo : 2048 ≤ v) (bound : v ≤ 0x10ffff) (room : out.length ≤ raw.length) :
    ∃ u, Encoding s u raw (out ++ [UInt8.ofNat
      (if v < 65536 then v/4096+224 else v/4096%64+128)]) 0xdca k v := by
  obtain ⟨a,pa,ga,fa⟩ := xd9d h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := xda4 pa
  obtain ⟨d,pd,gd⟩ := xda9 pb
  obtain ⟨e,pe,ge⟩ := xdad pd
  obtain ⟨f,pf,gf⟩ := xdb0 pe
  obtain ⟨g,pg,gg⟩ := xdb3 pf
  obtain ⟨y,py,gy⟩ := xdb6 pg
  have hy := h.next py (by
    intro r n m
    rw [gy,gg,gf,ge,gd,gb,ga]
    simp only [setReg,ite_eq_right n,ite_eq_right m])
  have flag : cond b 2 = decide (v < 65536) := by rw [fb,fa,h.scalar,toWord32 bound]
  have front : dword g 1 = if v < 65536 then 224 else 128 := by
    rw [dword,gg,gf,ge,gd,flag]
    change ((if decide (v < 65536) then dword b 11 else dword b 1).setWidth 64).setWidth 32 = _
    rw [narrow32,show dword b 11 = 224 by rw [dword,gb,ga]; exact h.headByte,
      show dword b 1 = 128 by rw [dword,gb]; rfl]
    simp only [decide_eq_true_eq]
  have src : dword d 13 = BitVec.ofNat 32 v := by rw [dword,gd,gb,ga]; exact h.scalar
  have part : dword g 2 = BitVec.ofNat 32 (v/4096%64) := by
    rw [dword,gg,dword,gf,dword,ge,src]
    change (((((((BitVec.ofNat 32 v).setWidth 64).setWidth 32 >>> 12).setWidth 64).setWidth 32
      &&& 63).setWidth 64).setWidth 32) = _
    rw [narrow32,narrow32,narrow32,six,toWord32 bound]
  have byte : octet y 2 = (UInt8.ofNat (if v < 65536 then v/4096+224 else v/4096%64+128)).toBitVec := by
    rw [octet,gy,part,front]
    by_cases lt : v < 65536
    · rw [ite_eq_left lt,ite_eq_left lt,Nat.mod_eq_of_lt (show v/4096 < 64 by omega)]
      exact (encodeBits ⟨v/4096,by omega⟩).1 (by dsimp; omega)
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact (encodeBits ⟨v/4096%64,by omega⟩).2.1
  obtain ⟨z,hz⟩ := hy.store l room _ byte xdb8 (fun p => xdba p)
  obtain ⟨m,pm,gm,fm⟩ := xdbd hz.toSite.tracked
  obtain ⟨u,pu,gu⟩ := xdc4 pm
  rw [fm,hz.scalar,toWord32 bound,decide_eq_false (by omega : ¬v < 128)] at pu
  exact ⟨u,hz.next pu (by intro r _ _; rw [gu,gm])⟩

omit [StackModel σ] in
private theorem encodeThird (l : StringLayout s raw) (h : Encoding s t raw out 0xdca k v)
    (bound : v ≤ 0x10ffff) (room : out.length ≤ raw.length) :
    ∃ u, Encoding s u raw (out ++ [UInt8.ofNat
      (if v < 2048 then v/64+192 else v/64%64+128)]) 0xdec k v := by
  obtain ⟨a,pa,ga⟩ := xdca h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := xdcc pa
  obtain ⟨d,pd,gd⟩ := xdd3 pb
  obtain ⟨e,pe,ge⟩ := xdd6 pd
  obtain ⟨f,pf,gf⟩ := xdd9 pe
  obtain ⟨g,pg,gg⟩ := xddc pf
  obtain ⟨y,py,gy⟩ := xddf pg
  obtain ⟨z,pz,gz⟩ := xde2 py
  obtain ⟨m,pm,gm⟩ := xde4 pz
  have hm := h.next pm (by
    intro r n q
    rw [gm,gz,gy,gg,gf,ge,gd,gb,ga]
    simp only [setReg,ite_eq_right n,ite_eq_right q])
  have flag : cond b 2 = decide (v < 2048) := by
    rw [fb,show dword a 13 = BitVec.ofNat 32 v by rw [dword,ga]; exact h.scalar,toWord32 bound]
  have front : dword y 1 = if v < 2048 then 64 else 0 := by
    rw [dword,gy,gg,gf,ge,dword,gd,flag,gb,ga,BitVec.xor_self]
    by_cases lt : v < 2048
    · rw [decide_eq_true lt,ite_eq_left lt]
      change (((mergeGPR 8 1 0).setWidth 32 <<< 6).setWidth 64).setWidth 32 = 64
      decide
    · rw [decide_eq_false lt,ite_eq_right lt]
      change (((mergeGPR 8 0 0).setWidth 32 <<< 6).setWidth 64).setWidth 32 = 0
      decide
  have src : dword e 13 = BitVec.ofNat 32 v := by rw [dword,ge,gd,gb,ga]; exact h.scalar
  have part : dword y 2 = BitVec.ofNat 32 (v/64%64) := by
    rw [dword,gy,dword,gg,dword,gf,src]
    change (((((((BitVec.ofNat 32 v).setWidth 64).setWidth 32 >>> 6).setWidth 64).setWidth 32
      &&& 63).setWidth 64).setWidth 32) = _
    rw [narrow32,narrow32,narrow32,six,toWord32 bound]
  have byte : octet m 2 = (UInt8.ofNat (if v < 2048 then v/64+192 else v/64%64+128)).toBitVec := by
    rw [octet,gm]
    change (mergeGPR 8 (octet z 2 ||| 128) (gpr z 2)).setWidth 8 = _
    rw [setWidth_mergeGPR8,octet,gz,part,front]
    by_cases lt : v < 2048
    · rw [ite_eq_left lt,ite_eq_left lt,Nat.mod_eq_of_lt (show v/64 < 64 by omega)]
      exact (encodeBits ⟨v/64,by omega⟩).2.2.1
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact (encodeBits ⟨v/64%64,by omega⟩).2.2.2.1
  exact hm.store l room _ byte xde7 (fun p => xde9 p)

private theorem encodeLast (l : StringLayout s raw) (h : Encoding s t raw out 0xdec k v)
    (bound : v ≤ 0x10ffff) (room : out.length ≤ raw.length) :
    ∃ u, BodyAt s u raw 0xaba k (out ++ [UInt8.ofNat (v%64+128)]) := by
  obtain ⟨a,pa,ga⟩ := xdec h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xdf0 pa
  obtain ⟨d,pd,gd⟩ := xdf7 pb
  have hd : BodyAt s d raw 0xbcc k out := by
    apply h.toBodyAt.move pd
    all_goals rw [gd,gb,ga]; rfl
  have part : dword a 13 = BitVec.ofNat 32 (v%64) := by
    rw [dword,ga,h.scalar]
    have mask := six (BitVec.ofNat 32 v) 0
    rw [BitVec.ushiftRight_zero,toWord32 bound,Nat.pow_zero,Nat.div_one] at mask
    rw [mask]; exact narrow32 _
  apply copyEscaped l hd room
  rw [octet,gd,gb,part]
  exact (encodeBits ⟨v%64,by omega⟩).2.1

private theorem encodeTwo (l : StringLayout s raw) (h : Encoding s t raw out 0xdca k v)
    (bound : v ≤ 0x10ffff) (room : out.length+2 ≤ raw.length) :
    ∃ u, BodyAt s u raw 0xaba k (out ++ [UInt8.ofNat
      (if v < 2048 then v/64+192 else v/64%64+128),UInt8.ofNat (v%64+128)]) := by
  obtain ⟨a,ha⟩ := encodeThird l h bound (by omega)
  obtain ⟨u,hu⟩ := encodeLast l ha bound (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  rw [List.append_assoc] at hu
  exact ⟨u,hu⟩

private theorem encodeThree (l : StringLayout s raw) (h : Encoding s t raw out 0xd9d k v)
    (lo : 2048 ≤ v) (bound : v ≤ 0x10ffff) (room : out.length+3 ≤ raw.length) :
    ∃ u, BodyAt s u raw 0xaba k (out ++ [UInt8.ofNat
      (if v < 65536 then v/4096+224 else v/4096%64+128),
      UInt8.ofNat (v/64%64+128), UInt8.ofNat (v%64+128)]) := by
  obtain ⟨a,ha⟩ := encodeSecond l h lo bound (by omega)
  obtain ⟨u,hu⟩ := encodeTwo l ha bound (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  rw [List.append_assoc,ite_eq_right (Nat.not_lt.mpr lo)] at hu
  exact ⟨u,hu⟩

private theorem encodingLoop (l : StringLayout s raw) (h : Encoding s t raw out 0xd65 k v)
    (bound : v ≤ 0x10ffff) (room : out.length+4 ≤ raw.length) :
    ∃ u, BodyAt s u raw 0xaba k (out ++ encodeScalar v) := by
  obtain ⟨a,ha⟩ := encodeStart h bound
  by_cases bmp : v < 65536
  · rw [ite_eq_left bmp] at ha
    obtain ⟨b,pb,gb,fb⟩ := xd94 ha.toSite.tracked
    obtain ⟨d,pd,gd⟩ := xd9b pb
    rw [fb,ha.scalar,toWord32 bound] at pd
    by_cases mid : v < 2048
    · rw [decide_eq_true mid] at pd
      obtain ⟨e,pe,ge,fe⟩ := xd85 pd
      obtain ⟨f,pf,gf⟩ := xd8c pe
      have val : dword d 13 = BitVec.ofNat 32 v := by rw [dword,gd,gb]; exact ha.scalar
      rw [fe,val,toWord32 bound] at pf
      by_cases low : v < 128
      · rw [decide_eq_true low] at pf
        have hf := ha.next pf (by intro r _ _; rw [gf,ge,gd,gb])
        rw [encodeScalar,ite_eq_left (by omega)]
        apply copyEscaped l hf.toBodyAt (by omega)
        have x := congrArg (BitVec.setWidth 8) hf.scalar
        rw [dword,BitVec.setWidth_setWidth_of_le _ (by decide)] at x
        apply x.trans
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth,toWord32 bound]
        rfl
      rw [decide_eq_false low] at pf
      obtain ⟨g,pg,gg⟩ := xd92 pf
      have hg := ha.next pg (by intro r _ _; rw [gg,gf,ge,gd,gb])
      obtain ⟨u,hu⟩ := encodeTwo l hg bound (by omega)
      rw [ite_eq_left mid] at hu
      rw [encodeScalar,ite_eq_right (by omega),ite_eq_left (by omega)]
      exact ⟨u,hu⟩
    rw [decide_eq_false mid] at pd
    have hd := ha.next pd (by intro r _ _; rw [gd,gb])
    obtain ⟨u,hu⟩ := encodeThree l hd (by omega) bound (by omega)
    rw [ite_eq_left bmp] at hu
    rw [encodeScalar,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact ⟨u,hu⟩
  rw [ite_eq_right bmp] at ha
  obtain ⟨b,hb⟩ := encodeFirst l ha (by omega) bound (by omega)
  obtain ⟨u,hu⟩ := encodeThree l hb (by omega) bound (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  rw [List.append_assoc,ite_eq_right bmp] at hu
  rw [encodeScalar,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨u,hu⟩

private def firstPC (v : Nat) :=
  if v = 0 ∨ (0xdc00 ≤ v ∧ v ≤ 0xdfff) then 0xab0
  else if 0xd800 ≤ v ∧ v ≤ 0xdbff then 0xcb5 else 0xd65

omit [StackModel σ] in
private theorem unitCheck (h : UnitAt s t raw out k none) :
    ∃ u, StrAt s u raw 0xab0 k out ∧ octet u 3 = 1 := by
  obtain ⟨a,pa,ga,fa⟩ := xc83 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xc85 pa
  rw [fa,dword,h.flag] at pb
  exact ⟨b,h.toStrAt.move pb (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga]),by rw [octet,gb,ga]; exact h.one⟩

set_option maxRecDepth 2048 in
omit [StackModel σ] in
private theorem unitClass {v : Nat} (bound : v ≤ 0xffff) (h : UnitAt s t raw out k (some v)) :
    ∃ u, AtDigit s u raw out (firstPC v) k ∧
      gpr u 13 = (BitVec.ofNat 32 v).setWidth 64 ∧ gpr u 11 = 0xe0 ∧ gpr u 10 = gpr u 5 + (-44#64) := by
  obtain ⟨val,e0,slot⟩ := h.decoded v rfl
  obtain ⟨zero,low,high⟩ := surrogate_checks bound
  have good {u : X86.State σ} {pc : Nat} (p : Cursor stringCode t u pc) (same : ∀ j, j ≠ 2 → gpr u j = gpr t j) :
      AtDigit s u raw out pc k ∧
      gpr u 13 = (BitVec.ofNat 32 v).setWidth 64 ∧ gpr u 11 = 0xe0 ∧ gpr u 10 = gpr u 5 + (-44#64) := by
    refine ⟨h.toAtDigit.later p (fun j ne _ _ _ _ _ => same j ne),?_,?_,?_⟩
    · rw [same 13 (by decide),val]
    · rw [same 11 (by decide),e0]
    · rw [same 10 (by decide),same 5 (by decide),slot]
  obtain ⟨a,pa,ga,fa⟩ := xc83 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xc85 pa
  rw [fa,dword,h.flag] at pb
  obtain ⟨d,pd,gd,fd⟩ := xc8b pb
  obtain ⟨e,pe,ge⟩ := xc8e pd
  have src : dword b 13 = BitVec.ofNat 32 v := by
    rw [dword,gb,ga,val,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  rw [fd,src,zero] at pe
  by_cases z : v = 0
  · rw [decide_eq_true z] at pe
    rw [firstPC,ite_eq_left (.inl z)]
    exact ⟨e,good pe (by intro j _; rw [ge,gd,gb,ga])⟩
  rw [decide_eq_false z] at pe
  obtain ⟨f,pf,gf⟩ := xc94 pe
  obtain ⟨g,pg,gg⟩ := xc97 pf
  obtain ⟨y,py,gy,fy⟩ := xc9d pg
  obtain ⟨r,pr,gr⟩ := xca3 py
  have mask : dword g 2 = BitVec.ofNat 32 v &&& 0xfffffc00 := by
    rw [dword,gg,dword,gf,dword,ge,gd]
    change (((((dword b 13).setWidth 64).setWidth 32) &&& 0xfffffc00).setWidth 64).setWidth 32 = _
    rw [src,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,
      BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  rw [fy,mask,low] at pr
  by_cases lo : 0xdc00 ≤ v ∧ v ≤ 0xdfff
  · rw [decide_eq_true lo] at pr
    rw [firstPC,ite_eq_left (.inr lo)]
    refine ⟨r,good pr ?_⟩
    intro j ne
    rw [gr,gy,gg,gf,ge,gd,gb,ga]
    simp only [setReg,ite_eq_right ne]
  rw [decide_eq_false lo] at pr
  obtain ⟨m,pm,gm,fm⟩ := xca9 pr
  obtain ⟨u,pu,gu⟩ := xcaf pm
  have mr : dword r 2 = dword g 2 := by rw [dword,gr,gy]; rfl
  rw [fm,mr,mask,high] at pu
  rw [firstPC,ite_eq_right (not_or.mpr ⟨z,lo⟩)]
  have br : (if !decide (0xd800 ≤ v ∧ v ≤ 0xdbff) then 0xd65 else 0xcb5) =
      (if 0xd800 ≤ v ∧ v ≤ 0xdbff then 0xcb5 else 0xd65) := by
    by_cases hi : 0xd800 ≤ v ∧ v ≤ 0xdbff <;> simp [hi]
  rw [br] at pu
  refine ⟨u,good pu ?_⟩
  intro j ne
  rw [gu,gm,gr,gy,gg,gf,ge,gd,gb,ga]
  simp only [setReg,ite_eq_right ne]

omit [Bindings] in
private theorem firstFailure {xs : Bytes} (bad : InvalidUnit xs) (fuel : Nat) (out : Bytes) :
    stringLoop (fuel+1) (92 :: 117 :: xs) out = ⟨false,out,(hex4 xs).rest⟩ := by
  have none : scalar xs = none := by
    rw [scalar,HexResult.result]
    cases eq : (hex4 xs).written with
    | none => rfl
    | some v =>
      simp only [Option.map_some,bind,Option.bind_some,ite_eq_left (bad v eq)]
  rw [stringLoop,escape,uEscape,none]
  change StringRun.mk false out (unicodeRest xs) = _
  simp only [unicodeRest]
  cases eq : (hex4 xs).written with
  | none => rfl
  | some v =>
    have low := bad v eq
    have notHigh : ¬(0xd800 ≤ v ∧ v ≤ 0xdbff) := by omega
    simp [notHigh]

private theorem rejectFirstUnit (l : StringLayout s raw) (small : raw.length < 2^63)
    (h : BodyAt s t raw 0xb43 (k+2) out) (tag : gpr t 13 = (117 : UInt8).toBitVec.setWidth 64)
    (one : octet t 3 = 1) (pos : gpr t 8 = inputPtr s (k+2))
    (stop : gpr t 1 = inputPtr s raw.length) (idx : gpr t 2 = inputPtr s k)
    (suffix : raw.drop (k+2) = xs) (len : k+2+xs.length = raw.length)
    (bad : InvalidUnit xs) :
    ∃ u, TracedStringReturn s u raw ⟨false,out,(hex4 xs).rest⟩ := by
  obtain ⟨a,ha,ga⟩ := unicodeArm h tag
  have state : AtDigit s a raw out 0xb65 (k+2) :=
    ⟨ha,by rw [ga,stop],by rw [octet,ga]; exact one⟩
  obtain ⟨b,hb⟩ := inlineRead l state small suffix len (by rw [ga,idx]) (by rw [ga,pos])
  have ready : ∃ u, StrAt s u raw 0xab0 (k+2+(xs.length - (hex4 xs).rest.length)) out ∧
      octet u 3 = 1 := by
    cases eq : (hex4 xs).written with
    | none => rw [eq] at hb; exact unitCheck hb
    | some v =>
      have ok : (hex4 xs).result = some (v,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
      rw [eq] at hb
      obtain ⟨d,hd,_⟩ := unitClass (hex4_spec ok).2.1 hb
      rw [firstPC,ite_eq_left (bad v eq)] at hd
      exact ⟨d,hd.toStrAt,hd.one⟩
  obtain ⟨d,hd,bl⟩ := ready
  obtain ⟨u,ret⟩ := controlReject l hd bl
  obtain ⟨le,drop⟩ := hex4_suffix xs
  refine ⟨u,completeString l ret hd.writes ?_ ?_⟩
  · rw [← List.drop_drop,suffix]; exact drop
  · dsimp only; omega

def CheckedBody (size : Nat) : Bytes → Prop
  | [] => True
  | [92] => True
  | 92 :: b :: rest =>
    if b = 117 then size < 2^63 ∧ (InvalidUnit rest ∨
      (∃ v, (hex4 rest).written = some v ∧ (v ≠ 0 ∧ (v < 0xd800 ∨ 0xdfff < v)) ∧
        CheckedBody size (hex4 rest).rest)) else CheckedBody size rest
  | b :: tail => b ≠ 34 → ¬b < 32 → CheckedBody size tail
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | (have := (hex4_suffix rest).1; omega)

omit [Bindings] in
private theorem checked_of_simple (size : Nat) {ys : Bytes} (h : NoUnicode ys) : CheckedBody size ys := by
  induction ys using NoUnicode.induct with
  | case1 => simp [CheckedBody]
  | case2 => simp [CheckedBody]
  | case3 b rest ih =>
    rw [NoUnicode] at h
    rw [CheckedBody,ite_eq_right h.1]
    exact ih h.2
  | case4 b tail no1 no2 ih =>
    rw [NoUnicode.eq_def] at h
    rw [CheckedBody.eq_def]
    split
    · trivial
    · trivial
    · rename_i c x eq
      cases eq
      exact (no2 c x rfl rfl).elim
    · rename_i x xs _ _ eq
      cases eq
      intro ne ctrl
      apply ih
      split at h
      · contradiction
      · rename_i eq
        cases eq
        exact (no1 rfl rfl).elim
      · rename_i c x eq
        cases eq
        exact (no2 c x rfl rfl).elim
      · rename_i eq
        cases eq
        exact h ne ctrl

private theorem acceptFirstUnit (l : StringLayout s raw) (small : raw.length < 2^63)
    (h : BodyAt s t raw 0xb43 (k+2) out) (tag : gpr t 13 = (117 : UInt8).toBitVec.setWidth 64)
    (one : octet t 3 = 1) (pos : gpr t 8 = inputPtr s (k+2))
    (stop : gpr t 1 = inputPtr s raw.length) (idx : gpr t 2 = inputPtr s k)
    (suffix : raw.drop (k+2) = xs) (len : k+2+xs.length = raw.length)
    (eq : (hex4 xs).written = some v) (good : v ≠ 0 ∧ (v < 0xd800 ∨ 0xdfff < v))
    (room : out.length ≤ k) :
    ∃ u, BodyAt s u raw 0xaba (k+6) (out ++ encodeScalar v) := by
  obtain ⟨a,ha,ga⟩ := unicodeArm h tag
  have state : AtDigit s a raw out 0xb65 (k+2) :=
    ⟨ha,by rw [ga,stop],by rw [octet,ga]; exact one⟩
  obtain ⟨b,hb⟩ := inlineRead l state small suffix len (by rw [ga,idx]) (by rw [ga,pos])
  have ok : (hex4 xs).result = some (v,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
  obtain ⟨size,bound,_⟩ := hex4_spec ok
  rw [eq,show xs.length - (hex4 xs).rest.length = 4 by omega] at hb
  obtain ⟨d,hd,val,head,_⟩ := unitClass bound hb
  rw [firstPC,ite_eq_right (by omega),ite_eq_right (by omega)] at hd
  have enc : Encoding s d raw out 0xd65 (k+6) v :=
    ⟨hd.toBodyAt,by rw [dword,val,narrow32],by rw [dword,head]; rfl⟩
  exact encodingLoop l enc (by omega) (by omega)

omit [Bindings] in
private theorem bmpEscape {xs : Bytes} (eq : (hex4 xs).written = some v)
    (good : v ≠ 0 ∧ (v < 0xd800 ∨ 0xdfff < v)) :
    escape (117 :: xs) = some (encodeScalar v,(hex4 xs).rest) := by
  have ok : (hex4 xs).result = some (v,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
  rw [escape,uEscape,scalar,ok]
  simp only [bind,Option.bind_some]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rfl

private structure AfterPair (s t : X86.State σ) (raw out : Bytes) (pc k v : Nat) (val : Option Nat)
    : Prop extends Binary.Site stringCode t pc where
  path : TracedFlow stringCode s t
  writes : StringWrites s raw k out t.external
  sp : gpr t 4 = slotSP s 6 - 0x28
  bp : gpr t 5 = slotSP s 1
  table : gpr t 14 = 0x100003320
  mask : gpr t 15 = 0x400000000002001
  scalar : dword t 13 = BitVec.ofNat 32 v
  one : octet t 3 = 1
  slots : ∀ a : X86.State σ, a.external = t.external → RestoredSlots s a out val

omit [StackModel σ] in
private theorem StrAt.spill {n : Nat} {a : Word} {b : BitVec n} (l : StringLayout s raw)
    (h : StrAt s t raw i k out) (w : PutBlock t u j a b)
    (mem : StringWrites s raw k out u.external)
    (range : (pcAt stringCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt stringCode.base).toNat + stringCode.bytes.length := by decide) :
    StrAt s u raw j k out :=
  ⟨⟨w.ready,w.rip,h.wide,(l.view mem).code⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.trace (.nil _)),mem,
    by rw [w.regs,h.sp],by rw [w.regs,h.ptr],by rw [w.regs,h.bp]⟩

private theorem pairCall (l : PairLayout s raw) (h : BodyAt s t raw 0xce1 k out)
    (one : octet t 3 = 1) (cur : gpr t 8 + 2 = inputPtr s (k+1))
    (dst : gpr t 10 = slotSP s 1 + (-44#64)) (high : dword t 13 = BitVec.ofNat 32 v)
    (tail : raw.drop (k+1) = xs) (len : k+1+xs.length = raw.length) :
    ∃ u, AfterPair s u raw out 0xcfe (k+1+(xs.length-(hex4 xs).rest.length)) v (hex4 xs).written ∧
      dword u 0 = (if (hex4 xs).written.isSome then 1 else 0) := by
  have layout := l.toStringLayout
  obtain ⟨a,wa⟩ := xce1 h.toSite (by rw [h.bp]; exact (l.slot h.writes).1)
  have ha := h.toStrAt.spill layout wa (by rw [wa.mem,h.bp]; exact .saveAx h.writes _)
  obtain ⟨b,wb⟩ := xce4 ha.toSite (by rw [ha.bp]; exact (l.slot ha.writes).2.1)
  have hb := ha.spill layout wb (by rw [wb.mem,ha.bp,wa.regs,h.dest]; exact .saveOut ha.writes)
  obtain ⟨d,pd,gd⟩ := xce8 hb.toSite.tracked
  have hd := hb.move pd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,we⟩ := xcec hd.toSite (by rw [hd.ptr,show gpr s 7 + 0 = gpr s 7 from BitVec.add_zero _]; exact (l.view hd.writes).write)
  have addr : gpr d 8 = inputPtr s (k+1) := by rw [gd,wb.regs,wa.regs]; exact cur
  have he := hd.consume layout (by omega) we addr
  obtain ⟨f,wf⟩ := xcef he.toSite (by rw [he.bp]; exact (l.slot he.writes).2.2.1)
  have hf := he.spill layout wf (by rw [wf.mem,he.bp,he.ptr]; exact .saveIn he.writes)
  obtain ⟨g,pg,gg⟩ := xcf3 hf.toSite.tracked
  obtain ⟨y,py,gy⟩ := xcf6 pg
  have hy := hf.move py (by rw [gy,gg]; rfl) (by rw [gy,gg]; rfl) (by rw [gy,gg]; rfl)
  have sp : pushAddr y = slotSP s 6 - 0x28 - 8 := congrArg (· - (8 : Word)) hy.sp
  obtain ⟨z,push⟩ := ToolsTrace.direct hy.toSite (by rw [sp]; exact (l.slot hy.writes).2.2.2)
    0xe30 0xcfe 0x132 rfl rfl rfl rfl (by decide)
  have frame : PairFrame s z raw out xs k t.external (dword t 0) := by
    refine ⟨h.writes,tail,len,push.sp.trans sp,(push.keep 5 (by decide)).trans hy.bp,
      (push.keep 7 (by decide)).trans hy.ptr,?_,?_⟩
    · rw [push.keep 6 (by decide),gy,gg,wf.regs,we.regs,gd,wb.regs,wa.regs]; exact dst
    · rw [push.mem,sp,py.mem,wf.mem,he.bp,he.ptr,we.mem,hd.ptr,show gpr s 7 + 0 = gpr s 7 from BitVec.add_zero _,addr,
        pd.mem,wb.mem,ha.bp,wa.regs,h.dest,wa.mem,h.bp]; rfl
  obtain ⟨code,hl⟩ := l.nested frame
  obtain ⟨u,hu⟩ := hex4_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ hl
  have writes : StringWrites s raw (k+1+(xs.length-(hex4 xs).rest.length)) out u.external := by
    rw [hu.mem]
    exact .nested hy.writes z xs tail len frame.sp frame.bp frame.src frame.dest (by rw [push.mem,sp])
  have ip : u.RIP = pcAt 0xcfe := by
    rw [hu.rip]
    change memLoad z.external (stackPtr z) 64 = _
    rw [push.sp,push.slot]
  have same : ∀ r ∈ preserved, r ≠ 12 → gpr u r = gpr t r := by
    intro r hr twelve
    have ne : r ≠ 4 ∧ r ≠ 6 ∧ r ≠ 8 := by
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst r <;> decide
    rw [hu.saved r hr,push.keep r (by simpa using ne.1),gy,gg,wf.regs,we.regs,gd,wb.regs,wa.regs]
    simp only [setReg,ite_eq_right ne.2.1,ite_eq_right twelve,ite_eq_right ne.2.2]
  have path := hy.path.join (u := z) (.cons (by rw [Member,hy.rip]; decide) push.trace (.nil _))
  refine ⟨u,⟨⟨hu.ready,ip,h.wide,(l.view writes).code⟩,.callee rfl path (hu.path.resume (by rw [ip]; exact push.resume)),writes,?_,?_,?_,?_,?_,?_,
    fun a eq => l.readBack frame a (eq.trans hu.mem)⟩,?_⟩
  · change stackPtr u = _
    rw [hu.sp,frame.sp,BitVec.sub_add_cancel]
  · rw [same 5 (by decide) (by decide),h.bp]
  · rw [same 14 (by decide) (by decide),h.table]
  · rw [same 15 (by decide) (by decide),h.mask]
  · rw [dword,same 13 (by decide) (by decide)]; exact high
  · rw [octet,same 3 (by decide) (by decide)]; exact one
  · rw [hu.result,← hex4_eq,HexResult.result]
    cases (hex4 xs).written <;> rfl

private def pairValue (x : Nat) (y : Option Nat) : Option Nat :=
  y.bind fun b => if 0xdc00 ≤ b ∧ b ≤ 0xdfff then some (0x10000+(x-0xd800)*1024+(b-0xdc00)) else none

private def PairNext (s t : X86.State σ) (raw out : Bytes) (k : Nat) (val : Option Nat) : Prop :=
  match val with
  | none => StrAt s t raw 0xab2 k out ∧ octet t 3 = 1 ∧ gpr t 0 = 0
  | some x => Encoding s t raw out 0xd65 k x

omit [Bindings] in
private theorem pairAdd {x y : Nat} (hi : 0xd800 ≤ x ∧ x ≤ 0xdbff) (lo : 0xdc00 ≤ y ∧ y ≤ 0xdfff) :
    ((BitVec.ofNat 32 x <<< 10) + BitVec.ofNat 32 y + 0xfca02400) =
      BitVec.ofNat 32 (0x10000+(x-0xd800)*1024+(y-0xdc00)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,toWord32 (v := x) (by omega),
    toWord32 (v := y) (by omega),Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  change (((x * 1024 % 4294967296 + y) % 4294967296 + 4238353408) % 4294967296) = _
  omega

private theorem combinePair {y : Nat} (h : BodyAt s t raw 0xd33 k out)
    (hi : 0xd800 ≤ v ∧ v ≤ 0xdbff) (lo : 0xdc00 ≤ y ∧ y ≤ 0xdfff)
    (xval : dword t 13 = BitVec.ofNat 32 v) (yval : dword t 1 = BitVec.ofNat 32 y)
    (head : dword t 11 = 0xe0) :
    ∃ u, Encoding s u raw out 0xd65 k (0x10000+(v-0xd800)*1024+(y-0xdc00)) := by
  obtain ⟨a,pa,ga⟩ := xd33 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xd37 pa
  obtain ⟨d,pd,gd⟩ := xd3a pb
  obtain ⟨e,pe,ge⟩ := xd41 pd
  obtain ⟨f,pf,gf,ff⟩ := xd43 pe
  obtain ⟨g,pg,gg⟩ := xd45 pf
  have one : octet e 2 = 1 := by
    rw [octet,ge]; exact setWidth_mergeGPR8 _ _
  rw [ff,one] at pg
  obtain ⟨u,pu,gu⟩ := xd4b pg
  refine ⟨u,h.move pu ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals first | (rw [gu,gg,gf,ge,gd,gb,ga]; rfl) | skip
  · have part : dword a 13 = BitVec.ofNat 32 v <<< 10 := by
      rw [dword,ga,xval]; exact narrow32 _
    have next : dword b 13 = (BitVec.ofNat 32 v <<< 10) + BitVec.ofNat 32 y := by
      rw [dword,gb,part,show dword a 1 = BitVec.ofNat 32 y by rw [dword,ga]; exact yval]
      exact narrow32 _
    rw [dword,gu,gg,gf,ge,gd,next,pairAdd hi lo]
    exact narrow32 _
  · rw [dword,gu,gg,gf,ge,gd,gb,ga]; exact head

omit [StackModel σ] in
private theorem badPairChar (h : StrAt s t raw 0xd5b k out) (one : octet t 3 = 1)
    (zero : octet t 2 = 0) : ∃ u, PairNext s u raw out k none := by
  obtain ⟨a,pa,ga⟩ := xd5b h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := xd5d pa
  obtain ⟨d,pd,gd⟩ := xd5f pb
  rw [fb,show octet a 2 = 0 by rw [octet,ga]; exact zero] at pd
  refine ⟨d,h.move pd ?_ ?_ ?_,?_,?_⟩
  all_goals first | (rw [gd,gb,ga]; rfl) | (rw [octet,gd,gb,ga]; exact one) | (rw [gd,gb,ga,BitVec.xor_self]; rfl)

omit [StackModel σ] in
private theorem endPair (h : StrAt s t raw 0xd4d k out) (one : octet t 3 = 1) :
    ∃ u, PairNext s u raw out k none := by
  obtain ⟨a,pa,ga⟩ := xd4d h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xd4f pa
  obtain ⟨d,pd,gd,fd⟩ := xd51 pb
  obtain ⟨e,pe,ge⟩ := xd53 pd
  rw [fd,show octet b 2 = 0 by rw [octet,gb,BitVec.xor_self]; rfl] at pe
  refine ⟨e,h.move pe ?_ ?_ ?_,?_,?_⟩
  all_goals first | (rw [ge,gd,gb,ga]; rfl) | (rw [octet,ge,gd,gb,ga]; exact one) |
    (rw [ge,gd,gb,ga,BitVec.xor_self,BitVec.xor_self]; rfl)

variable {val : Option Nat}

omit [StackModel σ] in
private theorem AfterPair.move (h : AfterPair s t raw out i k v val) (p : Cursor stringCode t u j)
    (same : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → gpr u r = gpr t r) : AfterPair s u raw out j k v val := by
  refine ⟨p.toSite,h.path.join p.route,by rw [p.mem]; exact h.writes,?_,?_,?_,?_,?_,?_,
    fun a eq => h.slots a (eq.trans p.mem)⟩
  · rw [same 4 (by decide) (by decide) (by decide),h.sp]
  · rw [same 5 (by decide) (by decide) (by decide),h.bp]
  · rw [same 14 (by decide) (by decide) (by decide),h.table]
  · rw [same 15 (by decide) (by decide) (by decide),h.mask]
  · rw [dword,same 13 (by decide) (by decide) (by decide)]; exact h.scalar
  · rw [octet,same 3 (by decide) (by decide) (by decide)]; exact h.one

omit [StackModel σ] in
private theorem badSecond (h : AfterPair s t raw out 0xdfc k v val) (zero : octet t 2 = 0) :
    ∃ u, PairNext s u raw out k none := by
  obtain ⟨a,pa,ga⟩ := xdfc h.toSite.tracked
  have bp : gpr a 5 = slotSP s 1 := by rw [ga]; exact h.bp
  obtain ⟨b,pb,gb⟩ := xdfe pa (by rw [bp]; exact (h.slots a pa.mem).savedOut)
  have bp' : gpr b 5 = slotSP s 1 := by rw [gb]; exact bp
  obtain ⟨d,pd,gd⟩ := xe02 pb (by rw [bp']; exact (h.slots b pb.mem).savedIn)
  obtain ⟨e,pe,ge⟩ := xe06 pd
  obtain ⟨f,pf,gf⟩ := xe09 pe
  obtain ⟨g,pg,gg,fg⟩ := xe0f pf
  obtain ⟨u,pu,gu⟩ := xe11 pg
  rw [fg,show octet f 2 = 0 by rw [octet,gf,ge,gd,gb,ga]; exact zero] at pu
  refine ⟨u,⟨pu.toSite,h.path.join pu.route,by rw [pu.mem]; exact h.writes,?_,?_,?_⟩,?_,?_⟩
  · rw [gu,gg,gf,ge,gd,gb,ga]; exact h.sp
  · rw [gu,gg,gf,ge,gd,bp',(h.slots b pb.mem).inValue]; rfl
  · rw [gu,gg,gf,ge,gd,gb,ga]; exact h.bp
  · rw [octet,gu,gg,gf,ge,gd,gb,ga]; exact h.one
  · rw [gu,gg,gf,ge,gd,gb,ga,BitVec.xor_self]; rfl

private theorem highLimit {y : Nat} (h : AfterPair s t raw out 0xd1a k v (some y))
    (hi : 0xd800 ≤ v ∧ v ≤ 0xdbff) (lo : 0xdc00 ≤ y) (le : y ≤ 0xffff)
    (byte : dword t 1 = BitVec.ofNat 32 y) (zero : octet t 2 = 0) :
    ∃ u, PairNext s u raw out k (pairValue v (some y)) := by
  obtain ⟨a,pa,ga,fa⟩ := xd1a h.toSite.tracked
  have bp : gpr a 5 = slotSP s 1 := by rw [ga]; exact h.bp
  obtain ⟨b,pb,gb,fb⟩ := xd20 pa (by rw [bp]; exact (h.slots a pa.mem).savedOut)
  have bp' : gpr b 5 = slotSP s 1 := by rw [gb]; exact bp
  obtain ⟨d,pd,gd,fd⟩ := xd24 pb (by rw [bp']; exact (h.slots b pb.mem).savedIn)
  obtain ⟨e,pe,ge,fe⟩ := xd28 pd
  obtain ⟨f,pf,gf,ff⟩ := xd2b pe
  obtain ⟨g,pg,gg⟩ := xd31 pf
  have body : BodyAt s g raw (if cond f 7 then 0xd5b else 0xd33) k out := by
    refine ⟨⟨pg.toSite,h.path.join pg.route,by rw [pg.mem]; exact h.writes,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [gg,gf,ge,gd,gb,ga]; exact h.sp
    · rw [gg,gf,ge,gd,bp',(h.slots b pb.mem).inValue]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; exact h.bp
    · rw [gg,gf,ge,gd,gb,bp,(h.slots a pa.mem).outValue]; rfl
    · rw [gg,gf,ge,gd,gb,ga]; exact h.table
    · rw [gg,gf,ge,gd,gb,ga]; exact h.mask
  rw [ff,fe,fd,fb,fa,byte,toWord32 (by omega)] at body
  simp only [pairValue,Option.bind_some]
  by_cases ok : y ≤ 0xdfff
  · rw [decide_eq_true ok] at body
    rw [ite_eq_left ⟨lo,ok⟩]
    exact combinePair body hi ⟨lo,ok⟩ (by rw [dword,gg,gf,ge,gd,gb,ga]; exact h.scalar)
      (by rw [dword,gg,gf,ge,gd,gb,ga]; exact byte) (by rw [dword,gg,gf]; rfl)
  rw [decide_eq_false ok] at body
  rw [ite_eq_right (by omega)]
  exact badPairChar body.toStrAt (by rw [octet,gg,gf,ge,gd,gb,ga]; exact h.one)
    (by rw [octet,gg,gf,ge,gd,gb,ga]; exact zero)

private theorem afterPair (h : AfterPair s t raw out 0xcfe k v (hex4 xs).written)
    (hi : 0xd800 ≤ v ∧ v ≤ 0xdbff)
    (ok : dword t 0 = (if (hex4 xs).written.isSome then 1 else 0)) :
    ∃ u, PairNext s u raw out k (pairValue v (hex4 xs).written) := by
  obtain ⟨a,pa,ga⟩ := xcfe h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := xd00 pa
  obtain ⟨d,pd,gd⟩ := xd02 pb
  have hd := h.move pd (by
    intro r _ _ ne
    rw [gd,gb,ga]; simp only [setReg,ite_eq_right ne])
  have zero : octet d 2 = 0 := by rw [octet,gd,gb,ga,BitVec.xor_self]; rfl
  rw [fb,show dword a 0 = dword t 0 by rw [dword,ga]; rfl,ok] at hd
  cases eq : (hex4 xs).written with
  | none =>
    rw [eq] at hd
    exact badSecond hd zero
  | some y =>
    rw [eq] at hd
    have site : AfterPair s d raw out 0xd08 k v (some y) := hd
    have bound := (hex4_spec (v := y) (s := xs) (tail := (hex4 xs).rest)
      (by rw [HexResult.result,eq]; rfl)).2.1
    obtain ⟨rd,value⟩ := (site.slots d rfl).result y rfl
    obtain ⟨e,pe,ge⟩ := xd08 site.toSite.tracked (by rw [site.bp]; exact rd)
    obtain ⟨f,pf,gf,ff⟩ := xd0b pe
    have bp : gpr f 5 = slotSP s 1 := by rw [gf,ge]; exact site.bp
    obtain ⟨g,pg,gg,fg⟩ := xd11 pf (by rw [bp]; exact (site.slots f pf.mem).savedAx)
    obtain ⟨z,pz,gz⟩ := xd14 pg
    have hz := site.move pz (by
      intro r a0 a1 _
      rw [gz,gg,gf,ge]; simp only [setReg,ite_eq_right a0,ite_eq_right a1])
    have byte : dword e 1 = BitVec.ofNat 32 y := by
      rw [dword,ge,site.bp,value]; exact narrow32 _
    have zero' : octet z 2 = 0 := by rw [octet,gz,gg,gf,ge]; exact zero
    rw [fg,ff,byte,toWord32 (by omega)] at hz
    by_cases lt : y < 0xdc00
    · rw [decide_eq_true lt] at hz
      simp only [pairValue,Option.bind_some,ite_eq_right (show ¬ (0xdc00 ≤ y ∧ y ≤ 0xdfff) by omega)]
      exact badSecond hz zero'
    rw [decide_eq_false lt] at hz
    exact highLimit hz hi (by omega) bound (by rw [dword,gz,gg,gf]; exact byte) zero'

private structure HighAt (s t : X86.State σ) (raw out : Bytes) (pc k v : Nat) : Prop
    extends AtDigit s t raw out pc k where
  high : dword t 13 = BitVec.ofNat 32 v
  dst : gpr t 10 = slotSP s 1 + (-44#64)

omit [StackModel σ] [DataModel σ] in
private theorem HighAt.move (h : HighAt s t raw out i k v) (p : Cursor stringCode t u j)
    (same : ∀ r, r ≠ 2 → r ≠ 8 → r ≠ 9 → gpr u r = gpr t r) : HighAt s u raw out j k v := by
  refine ⟨⟨h.toBodyAt.move p ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩,?_,?_⟩
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · apply same <;> decide
  · rw [same 1 (by decide) (by decide) (by decide),h.stop]
  · rw [octet,same 3 (by decide) (by decide) (by decide)]; exact h.one
  · rw [dword,same 13 (by decide) (by decide) (by decide)]; exact h.high
  · rw [same 10 (by decide) (by decide) (by decide),h.dst]

private def probePC (c : UInt8) (next : Nat) : Bytes → Nat
  | [] => 0xd4d
  | b :: _ => if b = c then next else 0xd5b

omit [StackModel σ] in
private theorem pairIndex (l : StringLayout s raw) (h : HighAt s t raw out 0xcb5 k v) :
    ∃ u, HighAt s u raw out 0xcb8 k v ∧ gpr u 8 = inputPtr s k := by
  have ptr : gpr t 7 + 0 = gpr s 7 := by rw [h.ptr]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := xcb5 h.toSite.tracked (by rw [ptr]; exact (l.view h.writes).cursor)
  refine ⟨a,h.move pa ?_,?_⟩
  · intro r _ ne _; rw [ga,setReg,ite_eq_right ne]
  · rw [ga,ptr,(l.view h.writes).cur]; rfl

omit [StackModel σ] in
private theorem slashProbe (l : StringLayout s raw) (h : HighAt s t raw out 0xcb8 k v)
    (idx : gpr t 8 = inputPtr s k) (tail : raw.drop k = xs) (len : k+xs.length = raw.length) :
    ∃ u, HighAt s u raw out (probePC 92 0xccd xs) k v ∧
      gpr u 8 = gpr t 8 ∧ (probePC 92 0xccd xs = 0xd5b → octet u 2 = 0) := by
  obtain ⟨a,pa,ga,fa⟩ := xcb8 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xcbb pa
  rw [fa,h.stop,idx] at pb
  cases xs with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    rw [len,beq_self_eq_true] at pb
    exact ⟨b,h.move pb (by intro r _ _ _; rw [gb,ga]),by rw [gb,ga],by intro eq; contradiction⟩
  | cons c rest =>
    rw [List.length_cons] at len
    have ne : inputPtr s k ≠ inputPtr s raw.length :=
      fun eq => (Nat.ne_of_lt (inputLt l (by omega))) (congrArg BitVec.toNat eq)
    rw [beq_eq_false_iff_ne.mpr ne] at pb
    obtain ⟨d,pd,gd⟩ := xcc1 pb
    have hd := h.move pd (by intro r n _ _; rw [gd,gb,ga,setReg,ite_eq_right n])
    have addr : gpr d 8 + 0 = inputPtr s k := by rw [gd,gb,ga,← idx]; exact BitVec.add_zero _
    have atByte : raw[k]? = some c := by rw [← List.head?_drop,tail]; rfl
    obtain ⟨rd,value⟩ := (l.view hd.writes).input k c atByte
    obtain ⟨e,pe,ge,fe⟩ := xcc3 pd (by rw [addr]; exact rd)
    obtain ⟨f,pf,gf⟩ := xcc7 pe
    have branch : ∀ b : UInt8, (if !(b.toBitVec == 92) then (0xd5b : Nat) else 0xccd) =
        (if b = 92 then 0xccd else 0xd5b) := by decide
    rw [fe,addr,value,branch] at pf
    refine ⟨f,h.move pf ?_,?_,?_⟩
    · intro r n _ _; rw [gf,ge,gd,gb,ga,setReg,ite_eq_right n]
    · rw [gf,ge,gd,gb,ga]; rfl
    · intro _; rw [octet,gf,ge,gd,BitVec.xor_self]; rfl

omit [StackModel σ] in
private theorem uProbe (l : StringLayout s raw) (h : HighAt s t raw out 0xcd4 k v)
    (idx : gpr t 9 = inputPtr s k) (tail : raw.drop k = xs) (len : k+xs.length = raw.length) :
    ∃ u, HighAt s u raw out (probePC 117 0xce1 xs) k v ∧
      gpr u 8 = gpr t 8 ∧ (probePC 117 0xce1 xs = 0xd5b → octet u 2 = 0) := by
  obtain ⟨a,pa,ga,fa⟩ := xcd4 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := xcd7 pa
  rw [fa,h.stop,idx] at pb
  cases xs with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    rw [len,beq_self_eq_true] at pb
    exact ⟨b,h.move pb (by intro r _ _ _; rw [gb,ga]),by rw [gb,ga],by intro eq; contradiction⟩
  | cons c rest =>
    rw [List.length_cons] at len
    have ne : inputPtr s k ≠ inputPtr s raw.length :=
      fun eq => (Nat.ne_of_lt (inputLt l (by omega))) (congrArg BitVec.toNat eq)
    rw [beq_eq_false_iff_ne.mpr ne] at pb
    obtain ⟨d,pd,gd⟩ := xcd9 pb
    have hd := h.move pd (by intro r n _ _; rw [gd,gb,ga,setReg,ite_eq_right n])
    have addr : gpr d 9 + 0 = inputPtr s k := by rw [gd,gb,ga,← idx]; exact BitVec.add_zero _
    have atByte : raw[k]? = some c := by rw [← List.head?_drop,tail]; rfl
    obtain ⟨rd,value⟩ := (l.view hd.writes).input k c atByte
    obtain ⟨e,pe,ge,fe⟩ := xcdb pd (by rw [addr]; exact rd)
    obtain ⟨f,pf,gf⟩ := xcdf pe
    have branch : ∀ b : UInt8, (if !(b.toBitVec == 117) then (0xd5b : Nat) else 0xce1) =
        (if b = 117 then 0xce1 else 0xd5b) := by decide
    rw [fe,addr,value,branch] at pf
    refine ⟨f,h.move pf ?_,?_,?_⟩
    · intro r n _ _; rw [gf,ge,gd,gb,ga,setReg,ite_eq_right n]
    · rw [gf,ge,gd,gb,ga]; rfl
    · intro _; rw [octet,gf,ge,gd,BitVec.xor_self]; rfl

omit [StackModel σ] in
private theorem pairConsume (l : StringLayout s raw) (h : HighAt s t raw out 0xccd k v)
    (lt : k < raw.length) (idx : gpr t 8 = inputPtr s k) :
    ∃ u, HighAt s u raw out 0xcd4 (k+1) v ∧ gpr u 8 = inputPtr s k ∧ gpr u 9 = inputPtr s (k+1) := by
  obtain ⟨a,pa,ga⟩ := xccd h.toSite.tracked
  have ha := h.move pa (by intro r _ _ ne; rw [ga,setReg,ite_eq_right ne])
  have ptr : gpr a 7 + 0 = gpr s 7 := by rw [ha.ptr]; exact BitVec.add_zero _
  obtain ⟨b,w⟩ := xcd1 ha.toSite (by rw [ptr]; exact (l.view ha.writes).write)
  have nxt : gpr a 9 = inputPtr s (k+1) := by rw [ga,idx,incInput]; rfl
  refine ⟨b,⟨⟨⟨ha.toStrAt.consume l lt w nxt,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · rw [w.regs,ha.dest]
  · rw [w.regs,ha.table]
  · rw [w.regs,ha.mask]
  · rw [w.regs,ha.stop]
  · rw [octet,w.regs]; exact ha.one
  · rw [dword,w.regs]; exact ha.high
  · rw [w.regs,ha.dst]
  · rw [w.regs,ga]; exact idx
  · rw [w.regs,nxt]

private def second (x : Nat) : Bytes → Option Nat × Bytes
  | 92 :: 117 :: tail => (pairValue x (hex4 tail).written,(hex4 tail).rest)
  | 92 :: tail => (none,tail)
  | tail => (none,tail)

omit [Bindings] in
private theorem secondOther {c : UInt8} {rest : Bytes} (ne : c ≠ 92) :
    second v (c::rest) = (none,c::rest) := by
  rw [second.eq_def]
  split
  · rename_i eq; cases eq; contradiction
  · rename_i eq; cases eq; contradiction
  · rfl

omit [Bindings] in
private theorem secondSlash {c : UInt8} {rest : Bytes} (ne : c ≠ 117) :
    second v (92::c::rest) = (none,c::rest) := by
  rw [second.eq_def]
  split
  · rename_i eq; cases eq; contradiction
  · rename_i eq; cases eq; rfl
  · rename_i impossible; exact (impossible _ rfl).elim

omit [Bindings] in
private theorem secondSpec (eq : (hex4 xs).written = some v) (hi : 0xd800 ≤ v ∧ v ≤ 0xdbff) :
    scalar xs = (second v (hex4 xs).rest).1.map (fun y => (y,(second v (hex4 xs).rest).2)) ∧
    unicodeRest xs = (second v (hex4 xs).rest).2 := by
  have ok : (hex4 xs).result = some (v,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
  rw [scalar,ok]
  simp only [bind,Option.bind_some,ite_eq_right (show ¬(v = 0 ∨ 0xdc00 ≤ v ∧ v ≤ 0xdfff) by omega),
    ite_eq_left hi,unicodeRest,eq]
  generalize (hex4 xs).rest = ys
  cases ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons c tail =>
    by_cases slash : c = 92
    · subst c
      cases tail with
      | nil => exact ⟨rfl,rfl⟩
      | cons d tail =>
        by_cases tag : d = 117
        · subst d
          simp only [second,pairValue,HexResult.result]
          cases (hex4 tail).written with
          | none => exact ⟨rfl,trivial⟩
          | some y =>
            simp only [Option.map_some,Option.bind_some]
            split <;> exact ⟨rfl,trivial⟩
        rw [secondSlash tag]
        constructor <;> split <;> first | rfl | (rename_i e; cases e; first | rfl | contradiction) | (rename_i e; exact (e _ rfl).elim)
    rw [secondOther slash]
    constructor <;> split <;> first | rfl | (rename_i e; cases e; first | rfl | contradiction) | (rename_i e; exact (e _ rfl).elim)

private theorem readSecond (l : PairLayout s raw) (h : HighAt s t raw out 0xcb5 k v)
    (hi : 0xd800 ≤ v ∧ v ≤ 0xdbff) (tail : raw.drop k = xs) (len : k+xs.length = raw.length) :
    ∃ u j, PairNext s u raw out j (second v xs).1 ∧ raw.drop j = (second v xs).2 ∧
      j+(second v xs).2.length = raw.length := by
  obtain ⟨a,ha,idx⟩ := pairIndex l.toStringLayout h
  obtain ⟨b,hb,r8,z⟩ := slashProbe l.toStringLayout ha idx tail len
  cases xs with
  | nil =>
    obtain ⟨u,hu⟩ := endPair hb.toStrAt hb.one
    exact ⟨u,k,hu,tail,len⟩
  | cons c rest =>
    rw [List.length_cons] at len
    by_cases slash : c = 92
    · subst c
      have rest1 : raw.drop (k+1) = rest := by rw [← List.drop_drop,tail]; rfl
      obtain ⟨d,hd,ptr,off⟩ := pairConsume l.toStringLayout hb (by omega) (r8.trans idx)
      obtain ⟨e,he,addr,zero⟩ := uProbe l.toStringLayout hd off rest1 (by omega)
      cases rest with
      | nil =>
        obtain ⟨u,hu⟩ := endPair he.toStrAt he.one
        exact ⟨u,k+1,hu,rest1,by simpa [second,Nat.add_assoc] using len⟩
      | cons m ys =>
        rw [List.length_cons] at len
        by_cases unicode : m = 117
        · subst m
          have rest2 : raw.drop (k+2) = ys := by rw [← List.drop_drop (j := k+1) (i := 1),rest1]; rfl
          have cur : gpr e 8 + 2 = inputPtr s (k+2) := by
            rw [addr,ptr,inputPtr,inputPtr,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
          obtain ⟨f,hf,ok⟩ := pairCall l he.toBodyAt he.one cur he.dst he.high rest2 (by omega)
          obtain ⟨u,hu⟩ := afterPair hf hi ok
          obtain ⟨size,rest⟩ := hex4_suffix ys
          refine ⟨u,k+2+(ys.length-(hex4 ys).rest.length),hu,?_,?_⟩
          · rw [← List.drop_drop,rest2]; exact rest
          · rw [second]; dsimp only; omega
        have pc : probePC 117 0xce1 (m::ys) = 0xd5b := by rw [probePC,ite_eq_right unicode]
        specialize zero pc
        rw [pc] at he
        obtain ⟨u,hu⟩ := badPairChar he.toStrAt he.one zero
        rw [secondSlash unicode]
        exact ⟨u,k+1,hu,rest1,by simp only [List.length_cons]; omega⟩
    have pc : probePC 92 0xccd (c::rest) = 0xd5b := by rw [probePC,ite_eq_right slash]
    specialize z pc
    rw [pc] at hb
    obtain ⟨u,hu⟩ := badPairChar hb.toStrAt hb.one z
    rw [secondOther slash]
    exact ⟨u,k,hu,tail,by simp only [List.length_cons]; omega⟩

private theorem pairStart (l : PairLayout s raw)
    (h : BodyAt s t raw 0xb43 (k+2) out) (tag : gpr t 13 = (117 : UInt8).toBitVec.setWidth 64)
    (one : octet t 3 = 1) (pos : gpr t 8 = inputPtr s (k+2))
    (stop : gpr t 1 = inputPtr s raw.length) (idx : gpr t 2 = inputPtr s k)
    (suffix : raw.drop (k+2) = xs) (len : k+2+xs.length = raw.length)
    (eq : (hex4 xs).written = some v) (hi : 0xd800 ≤ v ∧ v ≤ 0xdbff) :
    ∃ u j, PairNext s u raw out j (second v (hex4 xs).rest).1 ∧
      raw.drop j = (second v (hex4 xs).rest).2 ∧
      j+(second v (hex4 xs).rest).2.length = raw.length := by
  obtain ⟨a,ha,ga⟩ := unicodeArm h tag
  have state : AtDigit s a raw out 0xb65 (k+2) :=
    ⟨ha,by rw [ga,stop],by rw [octet,ga]; exact one⟩
  obtain ⟨b,hb⟩ := inlineRead l.toStringLayout state l.small suffix len (by rw [ga,idx]) (by rw [ga,pos])
  have ok : (hex4 xs).result = some (v,(hex4 xs).rest) := by rw [HexResult.result,eq]; rfl
  obtain ⟨size,bound,_⟩ := hex4_spec ok
  rw [eq] at hb
  obtain ⟨d,hd,val,_,slot⟩ := unitClass bound hb
  rw [firstPC,ite_eq_right (by omega),ite_eq_left hi] at hd
  exact readSecond l ⟨hd,by rw [dword,val,narrow32],by rw [slot,hd.bp]⟩ hi
    (by rw [← List.drop_drop,suffix]; exact (hex4_suffix xs).2) (by omega)

omit [StackModel σ] in
private theorem casesFirst (h : CheckedBody raw.length (92::117::xs) ∨ PairLayout s raw) :
    raw.length < 2^63 ∧ (InvalidUnit xs ∨
      (∃ v, (hex4 xs).written = some v ∧ (v ≠ 0 ∧ (v < 0xd800 ∨ 0xdfff < v)) ∧
        (CheckedBody raw.length (hex4 xs).rest ∨ PairLayout s raw)) ∨
      (∃ v, (hex4 xs).written = some v ∧ (0xd800 ≤ v ∧ v ≤ 0xdbff) ∧ PairLayout s raw)) := by
  rcases h with h | l
  · rw [CheckedBody,ite_eq_left rfl] at h
    obtain ⟨small,bad | ⟨v,eq,good,more⟩⟩ := h
    · exact ⟨small,.inl bad⟩
    · exact ⟨small,.inr (.inl ⟨v,eq,good,.inl more⟩)⟩
  refine ⟨l.small,?_⟩
  cases eq : (hex4 xs).written with
  | none => exact .inl (by intro v h; rw [eq] at h; contradiction)
  | some v =>
    by_cases bad : v = 0 ∨ (0xdc00 ≤ v ∧ v ≤ 0xdfff)
    · exact .inl (by intro y h; rw [eq] at h; cases h; exact bad)
    by_cases hi : 0xd800 ≤ v ∧ v ≤ 0xdbff
    · exact .inr (.inr ⟨v,rfl,hi,l⟩)
    exact .inr (.inl ⟨v,rfl,by omega,.inr l⟩)

private theorem bodyLoop {fuel : Nat} (l : StringLayout s raw) (h : BodyAt s t raw 0xaba k out)
    (suffix : raw.drop k = xs) (len : k + xs.length = raw.length)
    (room : out.length ≤ k) (plain : CheckedBody raw.length xs ∨ PairLayout s raw) (enough : xs.length ≤ fuel) :
    ∃ u, TracedStringReturn s u raw (stringLoop fuel xs out) := by
  induction fuel generalizing xs k t out with
  | zero =>
    have empty : xs = [] := by simpa using enough
    rw [empty] at suffix len ⊢
    rw [List.length_nil,Nat.add_zero] at len
    obtain ⟨a,ha,_,_⟩ := bodyCheck l h (by omega)
    rw [ite_eq_right (by omega)] at ha
    obtain ⟨u,ret⟩ := strReject l ha.toStrAt
    exact ⟨u,completeString l ret ha.writes suffix len⟩
  | succ fuel ih =>
    cases xs with
    | nil =>
      rw [List.length_nil,Nat.add_zero] at len
      obtain ⟨a,ha,_,_⟩ := bodyCheck l h (by omega)
      rw [ite_eq_right (by omega)] at ha
      obtain ⟨u,ret⟩ := strReject l ha.toStrAt
      exact ⟨u,completeString l ret ha.writes suffix len⟩
    | cons b xs =>
      rw [List.length_cons] at len enough
      have lt : k < raw.length := by omega
      have atByte : raw[k]? = some b := by rw [← List.head?_drop,suffix]; rfl
      have tail : raw.drop (k+1) = xs := by rw [← List.drop_drop,suffix]; rfl
      obtain ⟨a,ha,idx,stop⟩ := bodyCheck l h (by omega)
      rw [ite_eq_left lt] at ha
      obtain ⟨d,hd,byte,p8,p1,p2⟩ := bodyLoad l ha lt atByte idx stop
      by_cases quote : b = 34
      · subst b
        rw [ite_eq_left rfl] at hd
        obtain ⟨e,he⟩ := closeQuote l hd (by omega) (by omega)
        obtain ⟨f,j,hf,rest,last⟩ := trailingLoop l he tail (by omega)
        obtain ⟨u,ret⟩ := exitBody l hf.toStrAt hf.done hf.ok
        exact ⟨u,completeString l ret hf.writes rest last⟩
      rw [ite_eq_right quote] at hd
      obtain ⟨e,he,val,one,e8,e1,e2⟩ := bodyClass hd byte
      by_cases ctrl : b < 32
      · rw [ite_eq_left ctrl] at he
        obtain ⟨u,ret⟩ := controlReject l he.toStrAt one
        have no : b ≠ 92 := by intro eq; subst b; contradiction
        simp only [stringLoop,ite_eq_left ctrl]
        exact ⟨u,completeString l ret he.writes tail (show k+1+xs.length = raw.length by omega)⟩
      rw [ite_eq_right ctrl] at he
      by_cases slash : b = 92
      · subst b
        rw [ite_eq_left rfl] at he
        obtain ⟨f,hf,gf⟩ := slashEOF he (e8.trans p8) (e1.trans p1) l (by omega)
        have bl : octet f 3 = 1 := by rw [octet,gf]; exact one
        cases xs with
        | nil =>
          rw [List.length_nil] at len
          rw [ite_eq_right (by omega)] at hf
          obtain ⟨u,ret⟩ := controlReject l hf.toStrAt bl
          exact ⟨u,completeString l ret hf.writes tail (show k+1+([] : Bytes).length = raw.length by omega)⟩
        | cons c rest =>
          rw [List.length_cons] at len enough
          have more : k+1 < raw.length := by omega
          rw [ite_eq_left more] at hf
          have next : raw[k+1]? = some c := by rw [← List.head?_drop,tail]; rfl
          have tail' : raw.drop (k+2) = rest := by rw [← List.drop_drop (j := k+1) (i := 1),tail]; rfl
          obtain ⟨g,hg,bg,og,g8,g1,g2⟩ := slashLoad l hf more next (by rw [gf,e2,p2]) bl
          by_cases uni : c = 117
          · subst c
            obtain ⟨small,bad | ⟨v,eq,good,more⟩ | ⟨v,eq,hi,frame⟩⟩ := casesFirst plain
            · rw [firstFailure bad]
              exact rejectFirstUnit l small hg bg og g8 (by rw [g1,gf,e1,p1]) g2 tail' (by omega) bad
            · obtain ⟨u,hu⟩ := acceptFirstUnit l small hg bg og g8 (by rw [g1,gf,e1,p1]) g2 tail'
                (by omega) eq good room
              have ok : (hex4 rest).result = some (v,(hex4 rest).rest) := by rw [HexResult.result,eq]; rfl
              obtain ⟨size,bound,_⟩ := hex4_spec ok
              have valid : v.isValidChar := by unfold Nat.isValidChar; omega
              have bytes := (encodeScalar_safe (by omega) valid).2
              have drop : raw.drop (k+6) = (hex4 rest).rest := by
                rw [← List.drop_drop (j := k+2) (i := 4),tail']
                have suffix := (hex4_suffix rest).2
                rw [show rest.length - (hex4 rest).rest.length = 4 by omega] at suffix
                exact suffix
              rw [stringLoop,bmpEscape eq good]
              exact ih hu drop (by omega) (by rw [List.length_append]; omega) more (by omega)
            obtain ⟨u,j,hu,tail2,len2⟩ := pairStart frame hg bg og g8 (by rw [g1,gf,e1,p1]) g2 tail' (by omega) eq hi
            obtain ⟨spec,left⟩ := secondSpec eq hi
            rw [stringLoop,escape,uEscape,spec]
            cases result : (second v (hex4 rest).rest).1 with
            | none =>
              rw [result,PairNext] at hu
              obtain ⟨z,ret⟩ := exitBody l hu.1 hu.2.1 hu.2.2
              simp only [Option.map_none,failedEscapeRest,left]
              exact ⟨z,completeString l ret hu.1.writes tail2 len2⟩
            | some x =>
              rw [result,PairNext] at hu
              have ok : scalar rest = some (x,(second v (hex4 rest).rest).2) := by rw [spec,result]; rfl
              obtain ⟨pos,valid,size⟩ := scalar_spec ok
              have bytes := (encodeScalar_safe pos valid).2
              have bound : x ≤ 0x10ffff := by unfold Nat.isValidChar at valid; omega
              obtain ⟨z,hz⟩ := encodingLoop l hu bound (by omega)
              simp only [Option.map_some]
              exact ih hz tail2 len2 (by rw [List.length_append]; omega) (.inr frame) (by omega)
          have restOK : CheckedBody raw.length rest ∨ PairLayout s raw := by
            rcases plain with p | p
            · rw [CheckedBody,ite_eq_right uni] at p; exact .inl p
            · exact .inr p
          obtain ⟨v,hv⟩ := simpleDispatch hg bg og uni
          rw [stringLoop,escapeByte_eq c rest uni]
          cases code : escapeByte c with
          | none =>
            rw [code,Dispatch] at hv
            simp only [Option.map_none,failedEscapeRest,ite_eq_right uni]
            obtain ⟨u,ret⟩ := controlReject l hv.1 hv.2
            exact ⟨u,completeString l ret hv.1.writes tail' (show k+2+rest.length = raw.length by omega)⟩
          | some x =>
            rw [code,Dispatch] at hv
            obtain ⟨y,hy⟩ := copyEscaped l hv.1 (by omega) hv.2
            exact ih hy tail' (by omega) (by simp; omega) restOK (by omega)
      rw [ite_eq_right slash] at he
      obtain ⟨f,hf⟩ := copyByte l he (by omega) val
      have more : CheckedBody raw.length xs ∨ PairLayout s raw := by
        rcases plain with plain | frame
        case inr => exact .inr frame
        left
        cases xs with
        | nil => simp [CheckedBody]
        | cons c rest =>
          rw [CheckedBody.eq_def] at plain
          split at plain
          all_goals rename_i eq; cases eq <;> first | contradiction | exact plain quote ctrl
      simp only [stringLoop,ite_eq_right ctrl]
      exact ih hf tail (by omega) (by simp; omega) more (by omega)

private theorem stringRunRet (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (plain : ∀ xs, space raw = 34 :: xs → CheckedBody raw.length xs ∨ PairLayout s raw) :
    ∃ t, TracedStringReturn s t raw (string raw) := by
  rw [string]
  split
  · rename_i xs opened
    obtain ⟨t,k,b,suffix,len⟩ := enterBody l h opened
    exact bodyLoop l b suffix len (Nat.zero_le _) (plain xs opened) (Nat.le_refl _)
  · rename_i other no
    have bad : (space raw).head? ≠ some 34 := by
      cases eq : space raw with
      | nil => simp
      | cons b tail =>
        intro head
        have q : b = 34 := Option.some.inj head
        subst b
        exact no _ eq
    obtain ⟨_,t,ret,w,_⟩ := string_no_quote_ret_traced l h bad
    obtain ⟨a,pa⟩ := strEnter l h
    obtain ⟨b,j,_,rest,len⟩ := leadingLoop l pa (xs := raw) (by simp) (by simp)
    rw [show raw.length - (space raw).length = j by omega] at w
    exact ⟨t,completeString l ret w rest len⟩

theorem string_checked_ret_traced (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (plain : ∀ xs, space raw = 34 :: xs → CheckedBody raw.length xs) :
    ∃ t, TracedStringReturn s t raw (string raw) :=
  stringRunRet l h (fun xs eq => .inl (plain xs eq))

theorem string_checked_ret (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (plain : ∀ xs, space raw = 34 :: xs → CheckedBody raw.length xs) :
    ∃ t, StringReturn s t raw (string raw) := by
  obtain ⟨u,r⟩ := string_checked_ret_traced l h plain
  exact ⟨u,r.forget⟩

theorem string_ret_traced (l : PairLayout s raw) (h : Binary.Site stringCode s 0xa30) :
    ∃ t, TracedStringReturn s t raw (string raw) :=
  stringRunRet l.toStringLayout h (fun _ _ => .inr l)

theorem string_ret (l : PairLayout s raw) (h : Binary.Site stringCode s 0xa30) :
    ∃ t, StringReturn s t raw (string raw) := by
  obtain ⟨u,r⟩ := string_ret_traced l h
  exact ⟨u,r.forget⟩

theorem string_simple_ret_traced (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (plain : ∀ xs, space raw = 34 :: xs → NoUnicode xs) :
    ∃ t, TracedStringReturn s t raw (string raw) :=
  string_checked_ret_traced l h (fun xs eq => checked_of_simple _ (plain xs eq))

theorem string_simple_ret (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (plain : ∀ xs, space raw = 34 :: xs → NoUnicode xs) :
    ∃ t, StringReturn s t raw (string raw) := by
  obtain ⟨u,r⟩ := string_simple_ret_traced l h plain
  exact ⟨u,r.forget⟩

theorem string_steps_traced (l : PairLayout s raw) (h : Binary.Site stringCode s 0xa30) :
    ∃ t n, Steps s t n ∧ TracedStringReturn s t raw (string raw) ∧
      gpr t 0 = (if (quotedField raw).isSome then 1 else 0) ∧
      ∀ v rest, quotedField raw = some (v,rest) →
        (memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - rest.length)) ∧
        v.length + 1 ≤ raw.length ∧ 0 ∉ v ∧
        ∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec := by
  obtain ⟨t,ret⟩ := string_ret_traced l h
  obtain ⟨n,steps⟩ := ret.returned.path.forget.path
  refine ⟨t,n,steps,ret,?_,?_⟩
  · rw [ret.returned.value,← string_eq,StringRun.result]
    cases (string raw).success <;> rfl
  · intro v rest ok
    rw [← string_eq] at ok
    obtain ⟨stores,nz,len⟩ := string_success ok
    have tail : (string raw).rest = rest := by
      unfold StringRun.result at ok
      split at ok
      · exact (Prod.mk.inj (Option.some.inj ok)).2
      · contradiction
    exact ⟨by rw [ret.cursor,tail],by omega,nz,by rw [← stores]; exact ret.output⟩

theorem string_steps (l : PairLayout s raw) (h : Binary.Site stringCode s 0xa30) :
    ∃ t n, Steps s t n ∧ StringReturn s t raw (string raw) ∧
      gpr t 0 = (if (quotedField raw).isSome then 1 else 0) ∧
      ∀ v rest, quotedField raw = some (v,rest) →
        (memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - rest.length)) ∧
        v.length + 1 ≤ raw.length ∧ 0 ∉ v ∧
        ∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec := by
  obtain ⟨u,n,p,r,v⟩ := string_steps_traced l h
  exact ⟨u,n,p,r.forget,v⟩

theorem string_checked_steps_traced (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (simple : ∀ xs, space raw = 34 :: xs → CheckedBody raw.length xs) :
    ∃ t n, Steps s t n ∧ TracedStringReturn s t raw (string raw) ∧
      gpr t 0 = (if (quotedField raw).isSome then 1 else 0) ∧
      ∀ v rest, quotedField raw = some (v,rest) →
        (memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - rest.length)) ∧
        v.length + 1 ≤ raw.length ∧ 0 ∉ v ∧
        ∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec := by
  obtain ⟨t,ret⟩ := string_checked_ret_traced l h simple
  obtain ⟨n,steps⟩ := ret.returned.path.forget.path
  refine ⟨t,n,steps,ret,?_,?_⟩
  · rw [ret.returned.value,← string_eq,StringRun.result]
    cases (string raw).success <;> rfl
  · intro v rest ok
    rw [← string_eq] at ok
    obtain ⟨stores,nz,len⟩ := string_success ok
    have tail : (string raw).rest = rest := by
      unfold StringRun.result at ok
      split at ok
      · exact (Prod.mk.inj (Option.some.inj ok)).2
      · contradiction
    exact ⟨by rw [ret.cursor,tail],by omega,nz,by rw [← stores]; exact ret.output⟩

theorem string_checked_steps (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (simple : ∀ xs, space raw = 34 :: xs → CheckedBody raw.length xs) :
    ∃ t n, Steps s t n ∧ StringReturn s t raw (string raw) ∧
      gpr t 0 = (if (quotedField raw).isSome then 1 else 0) ∧
      ∀ v rest, quotedField raw = some (v,rest) →
        (memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - rest.length)) ∧
        v.length + 1 ≤ raw.length ∧ 0 ∉ v ∧
        ∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec := by
  obtain ⟨u,n,p,r,v⟩ := string_checked_steps_traced l h simple
  exact ⟨u,n,p,r.forget,v⟩

theorem string_simple_steps_traced (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (simple : ∀ xs, space raw = 34 :: xs → NoUnicode xs) :
    ∃ t n, Steps s t n ∧ TracedStringReturn s t raw (string raw) ∧
      gpr t 0 = (if (quotedField raw).isSome then 1 else 0) ∧
      ∀ v rest, quotedField raw = some (v,rest) →
        (memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - rest.length)) ∧
        v.length + 1 ≤ raw.length ∧ 0 ∉ v ∧
        ∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec := by
  exact string_checked_steps_traced l h (fun xs eq => checked_of_simple _ (simple xs eq))

theorem string_simple_steps (l : StringLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (simple : ∀ xs, space raw = 34 :: xs → NoUnicode xs) :
    ∃ t n, Steps s t n ∧ StringReturn s t raw (string raw) ∧
      gpr t 0 = (if (quotedField raw).isSome then 1 else 0) ∧
      ∀ v rest, quotedField raw = some (v,rest) →
        (memLoad t.external (gpr s 7) 64 = inputPtr s (raw.length - rest.length)) ∧
        v.length + 1 ≤ raw.length ∧ 0 ∉ v ∧
        ∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec := by
  obtain ⟨u,n,p,r,v⟩ := string_simple_steps_traced l h simple
  exact ⟨u,n,p,r.forget,v⟩

theorem hex4_invalid_ret_traced (h : Binary.Site hex4Code s 0xe30)
    (layout : HexLayout s [48,49,103,50]) :
    ∃ t n, Steps s t n ∧ TracedHexReturn s t [48,49,103,50] ∧
      dword t 0 = 0 ∧ t.external = afterDigits s 3 := by
  obtain ⟨t,n,steps,r⟩ := hex4_steps_traced h layout
  refine ⟨t,n,steps,r,?_,?_⟩
  · rw [r.result]; rfl
  · rw [r.mem,finalHexMemory,ite_eq_right (by decide),hex4_bad_digit]; rfl

theorem hex4_invalid_ret (h : Binary.Site hex4Code s 0xe30)
    (layout : HexLayout s [48,49,103,50]) :
    ∃ t n, Steps s t n ∧ HexReturn s t [48,49,103,50] ∧
      dword t 0 = 0 ∧ t.external = afterDigits s 3 := by
  obtain ⟨u,n,p,r,v,m⟩ := hex4_invalid_ret_traced h layout
  exact ⟨u,n,p,r.forget,v,m⟩

theorem string_utf8_steps_traced (l : PairLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (valid : text raw = true) :
    ∃ t n, Steps s t n ∧ TracedStringReturn s t raw (string raw) ∧
      (gpr t 0 = 1 ↔ ∃ v rest, quotedField raw = some (v,rest) ∧ text v = true ∧
        text rest = true ∧ 0 ∉ v ∧ v.length+1 ≤ raw.length ∧
        (∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec)) := by
  obtain ⟨t,n,p,r,value,out⟩ := string_steps_traced l h
  refine ⟨t,n,p,r,?_⟩
  rw [value]
  constructor
  · intro ok
    cases eq : quotedField raw with
    | none => rw [eq] at ok; contradiction
    | some pair =>
      obtain ⟨v,rest⟩ := pair
      obtain ⟨_,len,nz,bytes⟩ := out _ _ eq
      rw [← string_eq] at eq
      obtain ⟨field,more⟩ := string_utf8 valid eq
      exact ⟨v,rest,rfl,field,more,nz,len,bytes⟩
  · rintro ⟨v,rest,eq,_⟩
    rw [eq]; rfl

theorem string_utf8_steps (l : PairLayout s raw) (h : Binary.Site stringCode s 0xa30)
    (valid : text raw = true) :
    ∃ t n, Steps s t n ∧ StringReturn s t raw (string raw) ∧
      (gpr t 0 = 1 ↔ ∃ v rest, quotedField raw = some (v,rest) ∧ text v = true ∧
        text rest = true ∧ 0 ∉ v ∧ v.length+1 ≤ raw.length ∧
        (∀ j b, (v ++ [0])[j]? = some b →
          memLoad t.external (gpr s 6 + BitVec.ofNat 64 j) 8 = b.toBitVec)) := by
  obtain ⟨u,n,p,r,v⟩ := string_utf8_steps_traced l h valid
  exact ⟨u,n,p,r.forget,v⟩

end Frames

section InlinedPath
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem xef1 (h : Cursor memcpyCode origin s 0xef1) :
    ∃ t, Cursor memcpyCode origin t 0xef4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xef4
    (mov_r64_r64_effect_step 0x100000ef1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ef1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xef4 (h : Cursor memcpyCode origin s 0xef4) :
    ∃ t, Cursor memcpyCode origin t 0xef7 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xef7
    (mov_r64_r64_effect_step 0x100000ef4 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000ef4 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xef7 (h : Cursor memcpyCode origin s 0xef7) :
    ∃ t, Cursor memcpyCode origin t 0xefa ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xefa
    (test_r64_r64_effect_step 0x100000ef7 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000ef7 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xefa [DataModel σ] (h : Cursor memcpyCode origin s 0xefa) :
    ∃ t, Cursor memcpyCode origin t (if cond s 4 then 0xf10 else 0xefc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xf10 else 0xefc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000efa) (jcc_rel8_effect_step 0x100000efa 4 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000efa) (jcc_rel8_effect_exact 0x100000efa 4 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xf10 else pcAt 0xefc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xefc (h : Cursor memcpyCode origin s 0xefc) :
    ∃ t, Cursor memcpyCode origin t 0xefe ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xefe
    (xor_r32_r32_effect_step 0x100000efc 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000efc 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xefe (h : Cursor memcpyCode origin s 0xefe) :
    ∃ t, Cursor memcpyCode origin t 0xf00 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf00
    (nop_66_effect_step 0x100000efe)
    (nop_66_effect_exact 0x100000efe)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf00 [DataModel σ] (h : Cursor memcpyCode origin s 0xf00) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, Cursor memcpyCode origin t 0xf04 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf04
    (movzx_r32_m8_effect_step_data 0x100000f00 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000f00 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem xf04 [DataModel σ] (h : Binary.Site memcpyCode s 0xf04)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0xf08 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 7) := by
  refine ToolsTrace.putBlock (n := 8) h 0xf08 w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x100000f04 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000f04 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xf08 (h : Cursor memcpyCode origin s 0xf08) :
    ∃ t, Cursor memcpyCode origin t 0xf0b ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf0b
    (inc_r64_effect_step 0x100000f08 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000f08 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xf0b (h : Cursor memcpyCode origin s 0xf0b) :
    ∃ t, Cursor memcpyCode origin t 0xf0e ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf0e
    (cmp_r64_r64_effect_step 0x100000f0b 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000f0b 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xf0e [DataModel σ] (h : Cursor memcpyCode origin s 0xf0e) :
    ∃ t, Cursor memcpyCode origin t (if cond s 5 then 0xf00 else 0xf10) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xf00 else 0xf10)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f0e) (jcc_rel8_effect_step 0x100000f0e 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f0e) (jcc_rel8_effect_exact 0x100000f0e 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xf00 else pcAt 0xf10) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf21 (h : Cursor memsetCode origin s 0xf21) :
    ∃ t, Cursor memsetCode origin t 0xf24 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf24
    (mov_r64_r64_effect_step 0x100000f21 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f21 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xf24 (h : Cursor memsetCode origin s 0xf24) :
    ∃ t, Cursor memsetCode origin t 0xf27 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf27
    (mov_r64_r64_effect_step 0x100000f24 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f24 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xf27 (h : Cursor memsetCode origin s 0xf27) :
    ∃ t, Cursor memsetCode origin t 0xf2a ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf2a
    (test_r64_r64_effect_step 0x100000f27 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000f27 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xf2a [DataModel σ] (h : Cursor memsetCode origin s 0xf2a) :
    ∃ t, Cursor memsetCode origin t (if cond s 4 then 0xf3c else 0xf2c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xf3c else 0xf2c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f2a) (jcc_rel8_effect_step 0x100000f2a 4 0x10) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f2a) (jcc_rel8_effect_exact 0x100000f2a 4 0x10) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xf3c else pcAt 0xf2c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf2c (h : Cursor memsetCode origin s 0xf2c) :
    ∃ t, Cursor memsetCode origin t 0xf2e ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf2e
    (xor_r32_r32_effect_step 0x100000f2c 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000f2c 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xf2e (h : Cursor memsetCode origin s 0xf2e) :
    ∃ t, Cursor memsetCode origin t 0xf30 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf30
    (nop_66_effect_step 0x100000f2e)
    (nop_66_effect_exact 0x100000f2e)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf30 [DataModel σ] (h : Binary.Site memsetCode s 0xf30)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0xf34 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 6) := by
  refine ToolsTrace.putBlock (n := 8) h 0xf34 w (octet s 6)
    (mov_m8_r8_rex_effect_step_data 0x100000f30 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000f30 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem xf34 (h : Cursor memsetCode origin s 0xf34) :
    ∃ t, Cursor memsetCode origin t 0xf37 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf37
    (inc_r64_effect_step 0x100000f34 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000f34 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xf37 (h : Cursor memsetCode origin s 0xf37) :
    ∃ t, Cursor memsetCode origin t 0xf3a ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf3a
    (cmp_r64_r64_effect_step 0x100000f37 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000f37 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xf3a [DataModel σ] (h : Cursor memsetCode origin s 0xf3a) :
    ∃ t, Cursor memsetCode origin t (if cond s 5 then 0xf30 else 0xf3c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xf30 else 0xf3c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f3a) (jcc_rel8_effect_step 0x100000f3a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f3a) (jcc_rel8_effect_exact 0x100000f3a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xf30 else pcAt 0xf3c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf41 (h : Cursor memcmpCode origin s 0xf41) :
    ∃ t, Cursor memcmpCode origin t 0xf44 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf44
    (mov_r64_r64_effect_step 0x100000f41 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f41 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xf44 (h : Cursor memcmpCode origin s 0xf44) :
    ∃ t, Cursor memcmpCode origin t 0xf47 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf47
    (test_r64_r64_effect_step 0x100000f44 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000f44 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xf47 [DataModel σ] (h : Cursor memcmpCode origin s 0xf47) :
    ∃ t, Cursor memcmpCode origin t (if cond s 4 then 0xf66 else 0xf49) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xf66 else 0xf49)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f47) (jcc_rel8_effect_step 0x100000f47 4 0x1d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f47) (jcc_rel8_effect_exact 0x100000f47 4 0x1d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xf66 else pcAt 0xf49) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf49 (h : Cursor memcmpCode origin s 0xf49) :
    ∃ t, Cursor memcmpCode origin t 0xf4b ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf4b
    (xor_r32_r32_effect_step 0x100000f49 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000f49 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xf4b (h : Cursor memcmpCode origin s 0xf4b) :
    ∃ t, Cursor memcmpCode origin t 0xf50 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf50
    (nop_m_effect_step 0x100000f4b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000f4b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf50 [DataModel σ] (h : Cursor memcmpCode origin s 0xf50) (rd : DataReadable s (gpr s 7 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, Cursor memcmpCode origin t 0xf54 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf54
    (movzx_r32_m8_effect_step_data 0x100000f50 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000f50 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xf54 [DataModel σ] (h : Cursor memcmpCode origin s 0xf54) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, Cursor memcmpCode origin t 0xf59 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf59
    (movzx_r32_m8_rex_effect_step_data 0x100000f54 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000f54 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xf59 (h : Cursor memcmpCode origin s 0xf59) :
    ∃ t, Cursor memcmpCode origin t 0xf5c ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == octet s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf5c
    (cmp_r8_r8_rex_effect_step 0x100000f59 0x44 0xc0 (by decide) (by decide))
    (cmp_r8_r8_rex_effect_exact 0x100000f59 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (octet s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xf5c [DataModel σ] (h : Cursor memcmpCode origin s 0xf5c) :
    ∃ t, Cursor memcmpCode origin t (if cond s 5 then 0xf6a else 0xf5e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xf6a else 0xf5e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f5c) (jcc_rel8_effect_step 0x100000f5c 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f5c) (jcc_rel8_effect_exact 0x100000f5c 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xf6a else pcAt 0xf5e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf5e (h : Cursor memcmpCode origin s 0xf5e) :
    ∃ t, Cursor memcmpCode origin t 0xf61 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf61
    (inc_r64_effect_step 0x100000f5e 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000f5e 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xf61 (h : Cursor memcmpCode origin s 0xf61) :
    ∃ t, Cursor memcmpCode origin t 0xf64 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf64
    (cmp_r64_r64_effect_step 0x100000f61 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000f61 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xf64 [DataModel σ] (h : Cursor memcmpCode origin s 0xf64) :
    ∃ t, Cursor memcmpCode origin t (if cond s 5 then 0xf50 else 0xf66) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xf50 else 0xf66)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f64) (jcc_rel8_effect_step 0x100000f64 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f64) (jcc_rel8_effect_exact 0x100000f64 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xf50 else pcAt 0xf66) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf66 (h : Cursor memcmpCode origin s 0xf66) :
    ∃ t, Cursor memcmpCode origin t 0xf68 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf68
    (xor_r32_r32_effect_step 0x100000f66 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000f66 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xf6a (h : Cursor memcmpCode origin s 0xf6a) :
    ∃ t, Cursor memcmpCode origin t 0xf6d ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf6d
    (sub_r32_r32_rex_effect_step 0x100000f6a 0x44 0xc0 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000f6a 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xf71 (h : Cursor strlenCode origin s 0xf71) :
    ∃ t, Cursor strlenCode origin t 0xf74 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf74
    (mov_r64_r64_effect_step 0x100000f71 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f71 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xf74 (h : Cursor strlenCode origin s 0xf74) :
    ∃ t, Cursor strlenCode origin t 0xf7b ∧
      gpr t = setReg (gpr s) 0 (-1#64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf7b
    (mov_r64_imm32_effect_step 0x100000f74 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100000f74 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xf7b (h : Cursor strlenCode origin s 0xf7b) :
    ∃ t, Cursor strlenCode origin t 0xf80 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf80
    (nop_m_effect_step 0x100000f7b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000f7b [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf80 [DataModel σ] (h : Cursor strlenCode origin s 0xf80) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< 0) + 1) 1) :
    ∃ t, Cursor strlenCode origin t 0xf85 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 1) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf85
    (cmp_m8_imm8_effect_step_data 0x100000f80 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x100000f80 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 1) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xf85 (h : Cursor strlenCode origin s 0xf85) :
    ∃ t, Cursor strlenCode origin t 0xf89 ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf89
    (lea_r64_effect_step 0x100000f85 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000f85 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xf89 [DataModel σ] (h : Cursor strlenCode origin s 0xf89) :
    ∃ t, Cursor strlenCode origin t (if cond s 5 then 0xf80 else 0xf8b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xf80 else 0xf8b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f89) (jcc_rel8_effect_step 0x100000f89 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f89) (jcc_rel8_effect_exact 0x100000f89 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xf80 else pcAt 0xf8b) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf91 (h : Cursor strcmpCode origin s 0xf91) :
    ∃ t, Cursor strcmpCode origin t 0xf94 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf94
    (mov_r64_r64_effect_step 0x100000f91 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000f91 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xf94 [DataModel σ] (h : Cursor strcmpCode origin s 0xf94) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Cursor strcmpCode origin t 0xf97 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf97
    (movzx_r32_m8_effect_step_data 0x100000f94 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000f94 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xf97 (h : Cursor strcmpCode origin s 0xf97) :
    ∃ t, Cursor strcmpCode origin t 0xf99 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf99
    (test_r8_r8_effect_step 0x100000f97 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000f97 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xf99 [DataModel σ] (h : Cursor strcmpCode origin s 0xf99) :
    ∃ t, Cursor strcmpCode origin t (if cond s 4 then 0xfb1 else 0xf9b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0xfb1 else 0xf9b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000f99) (jcc_rel8_effect_step 0x100000f99 4 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000f99) (jcc_rel8_effect_exact 0x100000f99 4 0x16) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xfb1 else pcAt 0xf9b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf9b (h : Cursor strcmpCode origin s 0xf9b) :
    ∃ t, Cursor strcmpCode origin t 0xf9e ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xf9e
    (inc_r64_effect_step 0x100000f9b 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000f9b 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem xf9e (h : Cursor strcmpCode origin s 0xf9e) :
    ∃ t, Cursor strcmpCode origin t 0xfa0 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfa0
    (nop_66_effect_step 0x100000f9e)
    (nop_66_effect_exact 0x100000f9e)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xfa0 [DataModel σ] (h : Cursor strcmpCode origin s 0xfa0) (rd : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, Cursor strcmpCode origin t 0xfa2 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == memLoad s.external (gpr s 6 + 0) 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfa2
    (cmp_r8_m8_effect_step_data 0x100000fa0 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (cmp_r8_m8_effect_exact_data 0x100000fa0 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (memLoad s.external (gpr s 6 + 0) 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xfa2 [DataModel σ] (h : Cursor strcmpCode origin s 0xfa2) :
    ∃ t, Cursor strcmpCode origin t (if cond s 5 then 0xfb1 else 0xfa4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xfb1 else 0xfa4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000fa2) (jcc_rel8_effect_step 0x100000fa2 5 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000fa2) (jcc_rel8_effect_exact 0x100000fa2 5 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xfb1 else pcAt 0xfa4) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xfa4 (h : Cursor strcmpCode origin s 0xfa4) :
    ∃ t, Cursor strcmpCode origin t 0xfa7 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfa7
    (inc_r64_effect_step 0x100000fa4 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000fa4 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem xfa7 [DataModel σ] (h : Cursor strcmpCode origin s 0xfa7) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, Cursor strcmpCode origin t 0xfaa ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfaa
    (movzx_r32_m8_effect_step_data 0x100000fa7 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000fa7 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xfaa (h : Cursor strcmpCode origin s 0xfaa) :
    ∃ t, Cursor strcmpCode origin t 0xfad ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfad
    (inc_r64_effect_step 0x100000faa 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000faa 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem xfad (h : Cursor strcmpCode origin s 0xfad) :
    ∃ t, Cursor strcmpCode origin t 0xfaf ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfaf
    (test_r8_r8_effect_step 0x100000fad 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x100000fad 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem xfaf [DataModel σ] (h : Cursor strcmpCode origin s 0xfaf) :
    ∃ t, Cursor strcmpCode origin t (if cond s 5 then 0xfa0 else 0xfb1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0xfa0 else 0xfb1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000faf) (jcc_rel8_effect_step 0x100000faf 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000faf) (jcc_rel8_effect_exact 0x100000faf 5 0xef) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xfa0 else pcAt 0xfb1) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xfb1 (h : Cursor strcmpCode origin s 0xfb1) :
    ∃ t, Cursor strcmpCode origin t 0xfb4 ∧
      gpr t = setReg (gpr s) 0 ((octet s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfb4
    (movzx_r32_r8_effect_step 0x100000fb1 0xc0 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x100000fb1 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xfb4 [DataModel σ] (h : Cursor strcmpCode origin s 0xfb4) (rd : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, Cursor strcmpCode origin t 0xfb7 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 6 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfb7
    (movzx_r32_m8_effect_step_data 0x100000fb4 1 (.base 6 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000fb4 1 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem xfb7 (h : Cursor strcmpCode origin s 0xfb7) :
    ∃ t, Cursor strcmpCode origin t 0xfb9 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xfb9
    (sub_r32_r32_effect_step 0x100000fb7 0xc8 (by decide))
    (sub_r32_r32_effect_exact 0x100000fb7 0xc8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x7c1 [DataModel σ] (h : Cursor toolArgsCode origin s 0x7c1) (rd : DataReadable s (0x10000c0c0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x7c8 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external (0x10000c0c0) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7c8
    (cmp_m8_imm8_effect_step_data 0x1000007c1 (.rip 0xb8f8) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000007c1 (.rip 0xb8f8) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (0x10000c0c0) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x7c8 [DataModel σ] (h : Cursor toolArgsCode origin s 0x7c8) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x989 else 0x7ce) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x989 else 0x7ce)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007c8) (jcc_rel32_effect_step 0x1000007c8 4 0x1bb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007c8) (jcc_rel32_effect_exact 0x1000007c8 4 0x1bb) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x989 else pcAt 0x7ce) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x7ce [DataModel σ] (h : Binary.Site toolArgsCode s 0x7ce)
    (w : DataWritable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, PutBlock s t 0x7d2 (gpr s 5 + (-88#64)) (gpr s 0) := by
  refine ToolsTrace.putBlock (n := 64) h 0x7d2 w (gpr s 0)
    (mov_m64_r64_effect_step_data 0x1000007ce 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000007ce 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x7d2 (h : Cursor toolArgsCode origin s 0x7d2) :
    ∃ t, Cursor toolArgsCode origin t 0x7d9 ∧
      gpr t = setReg (gpr s) 7 (0x10000c0c0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7d9
    (lea_r64_effect_step 0x1000007d2 0x48 (by decide) 7 (.rip 0xb8e7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000007d2 0x48 (by decide) 7 (.rip 0xb8e7) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x7de (h : Cursor toolArgsCode origin s 0x7de) :
    ∃ t, Cursor toolArgsCode origin t 0x7e4 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 0).toNat ≤ 255) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7e4
    (cmp_rax_imm32_effect_step 0x1000007de 0x48 0xff (by decide))
    (cmp_rax_imm32_effect_exact 0x1000007de 0x48 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) 255 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x7e4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x7e4) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 7 then 0x989 else 0x7ea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x989 else 0x7ea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000007e4) (jcc_rel32_effect_step 0x1000007e4 7 0x19f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000007e4) (jcc_rel32_effect_exact 0x1000007e4 7 0x19f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x989 else pcAt 0x7ea) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x7ea (h : Cursor toolArgsCode origin s 0x7ea) :
    ∃ t, Cursor toolArgsCode origin t 0x7ef ∧
      gpr t = setReg (gpr s) 2 (262) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7ef
    (mov_r32_imm32_effect_step 0x1000007ea 0xba (by decide) 0x106)
    (mov_r32_imm32_effect_exact 0x1000007ea 0xba (by decide) 0x106)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x7ef (h : Cursor toolArgsCode origin s 0x7ef) :
    ∃ t, Cursor toolArgsCode origin t 0x7f6 ∧
      gpr t = setReg (gpr s) 7 (gpr s 5 + (-384#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7f6
    (lea_r64_effect_step 0x1000007ef 0x48 (by decide) 7 (.base 5 (.d32 0xfffffe80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000007ef 0x48 (by decide) 7 (.base 5 (.d32 0xfffffe80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x7f6 (h : Cursor toolArgsCode origin s 0x7f6) :
    ∃ t, Cursor toolArgsCode origin t 0x7f8 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x7f8
    (xor_r32_r32_effect_step 0x1000007f6 0xf6 (by decide))
    (xor_r32_r32_effect_exact 0x1000007f6 0xf6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem x7fd [DataModel σ] (h : Binary.Site toolArgsCode s 0x7fd)
    (w : DataWritable s (gpr s 5 + (-384#64)) 4) :
    ∃ t, PutBlock s t 0x807 (gpr s 5 + (-384#64)) (0x726f772f#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x807 w (0x726f772f#32)
    (mov_m32_imm32_effect_step_data 0x1000007fd (.base 5 (.d32 0xfffffe80)) (by decide) (by decide) (by decide) 0x726f772f)
    (mov_m32_imm32_effect_exact_data 0x1000007fd (.base 5 (.d32 0xfffffe80)) (by decide) (by decide) (by decide) 0x726f772f)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

private theorem x807 (h : Cursor toolArgsCode origin s 0x807) :
    ∃ t, Cursor toolArgsCode origin t 0x809 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x809
    (xor_r32_r32_effect_step 0x100000807 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000807 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x809 [DataModel σ] (h : Cursor toolArgsCode origin s 0x809) (rd : DataReadable s (0x10000c0c0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x810 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (0x10000c0c0) 8 == 47) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x810
    (cmp_m8_imm8_effect_step_data 0x100000809 (.rip 0xb8b0) (by decide) (by decide) (by decide) 0x2f)
    (cmp_m8_imm8_effect_exact_data 0x100000809 (.rip 0xb8b0) (by decide) (by decide) (by decide) 0x2f)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (0x10000c0c0) 8) 47 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x810 [DataModel σ] (h : Binary.Site toolArgsCode s 0x810)
    (wr : DataWritable s (gpr s 5 + (-380#64)) 1) :
    ∃ t, PutBlock s t 0x817 (gpr s 5 + (-380#64)) (107#8) ∧ cond t 5 = cond s 5 := by
  obtain ⟨t,w⟩ := ToolsTrace.putBlock (n := 8) h 0x817 wr (107#8)
    (mov_m8_imm8_effect_step_data 0x100000810 (.base 5 (.d32 0xfffffe84)) (by decide) (by decide) (by decide) 0x6b)
    (mov_m8_imm8_effect_exact_data 0x100000810 (.base 5 (.d32 0xfffffe84)) (by decide) (by decide) (by decide) 0x6b)
    ⟨h.rip,wr⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8Effect]) rfl)

  have code := h.part [0xc6,0x85,0x84,0xfe,0xff,0xff,0x6b] rfl rfl
  obtain ⟨u,step,_,e⟩ := (mov_m8_imm8_effect_step_data 0x100000810 (.base 5 (.d32 0xfffffe84)) (by decide) (by decide) (by decide) 0x6b) s h.ready code ⟨h.rip,wr⟩
  have eq := CoreTransfer.deterministic w.next step
  subst u
  have flags : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by simp [movM8Imm8Effect]) rfl
  exact ⟨t,w,by rw [CoreTransfer.cond,CoreTransfer.cond,flags]⟩

private theorem x817 (h : Cursor toolArgsCode origin s 0x817) :
    ∃ t, Cursor toolArgsCode origin t 0x81a ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x81a
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000817 5 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000817 5 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x81a (h : Cursor toolArgsCode origin s 0x81a) :
    ∃ t, Cursor toolArgsCode origin t 0x81e ∧
      gpr t = setReg (gpr s) 8 (gpr s 0 + (gpr s 0 <<< 2) + 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x81e
    (lea_r64_effect_step 0x10000081a 0x4c (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000081a 0x4c (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem x81e (h : Cursor toolArgsCode origin s 0x81e) :
    ∃ t, Cursor toolArgsCode origin t 0x825 ∧
      gpr t = setReg (gpr s) 15 (0x10000c0c0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x825
    (lea_r64_effect_step 0x10000081e 0x4c (by decide) 7 (.rip 0xb89b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000081e 0x4c (by decide) 7 (.rip 0xb89b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem x825 (h : Cursor toolArgsCode origin s 0x825) :
    ∃ t, Cursor toolArgsCode origin t 0x828 ∧
      gpr t = setReg (gpr s) 14 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x828
    (mov_r64_r64_effect_step 0x100000825 0x4d 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000825 0x4d 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem x828 (h : Cursor toolArgsCode origin s 0x828) :
    ∃ t, Cursor toolArgsCode origin t 0x830 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x830
    (nop_m_effect_step 0x100000828 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000828 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x830 [DataModel σ] (h : Cursor toolArgsCode origin s 0x830) (rd : DataReadable s (gpr s 14 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x834 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 14 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x834
    (movzx_r32_m8_rex_effect_step_data 0x100000830 0x41 (by decide) 1 (.base 14 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x100000830 0x41 (by decide) 1 (.base 14 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x834 (h : Cursor toolArgsCode origin s 0x834) :
    ∃ t, Cursor toolArgsCode origin t 0x837 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 1 == 47) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x837
    (cmp_r32_imm8_effect_step 0x100000834 0xf9 0x2f (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000834 0xf9 0x2f (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) 47 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x837 [DataModel σ] (h : Cursor toolArgsCode origin s 0x837) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x83e else 0x839) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x83e else 0x839)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000837) (jcc_rel8_effect_step 0x100000837 5 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000837) (jcc_rel8_effect_exact 0x100000837 5 0x5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x83e else pcAt 0x839) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x839 (h : Cursor toolArgsCode origin s 0x839) :
    ∃ t, Cursor toolArgsCode origin t 0x83c ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x83c
    (inc_r64_effect_step 0x100000839 0x49 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000839 0x49 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

private theorem x83c [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x83c) :
    ∃ t, Cursor toolArgsCode origin t 0x830 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x830
    (jmp_rel8_effect_step_data 0x10000083c 0xf2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000083c 0xf2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x83e (h : Cursor toolArgsCode origin s 0x83e) :
    ∃ t, Cursor toolArgsCode origin t 0x840 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 1 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x840
    (test_r32_r32_effect_step 0x10000083e 0xc9 (by decide))
    (test_r32_r32_effect_exact 0x10000083e 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 1 &&& dword s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x840 [DataModel σ] (h : Cursor toolArgsCode origin s 0x840) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x942 else 0x846) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x942 else 0x846)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000840) (jcc_rel32_effect_step 0x100000840 4 0xfc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000840) (jcc_rel32_effect_exact 0x100000840 4 0xfc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x942 else pcAt 0x846) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x846 (h : Cursor toolArgsCode origin s 0x846) :
    ∃ t, Cursor toolArgsCode origin t 0x848 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x848
    (xor_r32_r32_effect_step 0x100000846 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000846 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x848 (h : Cursor toolArgsCode origin s 0x848) :
    ∃ t, Cursor toolArgsCode origin t 0x84b ∧
      gpr t = setReg (gpr s) 15 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x84b
    (mov_r64_r64_effect_step 0x100000848 0x4d 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000848 0x4d 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem x84b [DataModel σ] (h : Cursor toolArgsCode origin s 0x84b) (rd : DataReadable s (gpr s 15 + 0) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x84f ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 15 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x84f
    (movzx_r32_m8_rex_effect_step_data 0x10000084b 0x41 (by decide) 2 (.base 15 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x10000084b 0x41 (by decide) 2 (.base 15 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x84f (h : Cursor toolArgsCode origin s 0x84f) :
    ∃ t, Cursor toolArgsCode origin t 0x851 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x851
    (test_r32_r32_effect_step 0x10000084f 0xd2 (by decide))
    (test_r32_r32_effect_exact 0x10000084f 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 2 &&& dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x851 [DataModel σ] (h : Cursor toolArgsCode origin s 0x851) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x860 else 0x853) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x860 else 0x853)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000851) (jcc_rel8_effect_step 0x100000851 4 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000851) (jcc_rel8_effect_exact 0x100000851 4 0xd) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x860 else pcAt 0x853) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x853 (h : Cursor toolArgsCode origin s 0x853) :
    ∃ t, Cursor toolArgsCode origin t 0x856 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 2 == 47) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x856
    (cmp_r32_imm8_effect_step 0x100000853 0xfa 0x2f (by decide) (by decide))
    (cmp_r32_imm8_effect_exact 0x100000853 0xfa 0x2f (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 47 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x856 [DataModel σ] (h : Cursor toolArgsCode origin s 0x856) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x860 else 0x858) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x860 else 0x858)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000856) (jcc_rel8_effect_step 0x100000856 4 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000856) (jcc_rel8_effect_exact 0x100000856 4 0x8) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x860 else pcAt 0x858) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x858 (h : Cursor toolArgsCode origin s 0x858) :
    ∃ t, Cursor toolArgsCode origin t 0x85b ∧
      gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x85b
    (inc_r64_effect_step 0x100000858 0x49 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000858 0x49 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem x85b (h : Cursor toolArgsCode origin s 0x85b) :
    ∃ t, Cursor toolArgsCode origin t 0x85e ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 - 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x85e
    (dec_r64_effect_step 0x10000085b 0x48 0xc8 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x10000085b 0x48 0xc8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x85e [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x85e) :
    ∃ t, Cursor toolArgsCode origin t 0x84b ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x84b
    (jmp_rel8_effect_step_data 0x10000085e 0xeb (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000085e 0xeb (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x860 (h : Cursor toolArgsCode origin s 0x860) :
    ∃ t, Cursor toolArgsCode origin t 0x863 ∧
      gpr t = setReg (gpr s) 9 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x863
    (mov_r64_r64_effect_step 0x100000860 0x49 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000860 0x49 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem x863 (h : Cursor toolArgsCode origin s 0x863) :
    ∃ t, Cursor toolArgsCode origin t 0x866 ∧
      gpr t = setReg (gpr s) 9 (-gpr s 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x866
    (neg_r64_effect_step 0x100000863 0x49 0xd9 (by decide) (by decide) (by decide))
    (neg_r64_effect_exact 0x100000863 0x49 0xd9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem x866 (h : Cursor toolArgsCode origin s 0x866) :
    ∃ t, Cursor toolArgsCode origin t 0x86a ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 9 == 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x86a
    (cmp_r64_imm8_effect_step 0x100000866 0x49 0xf9 0x2 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000866 0x49 0xf9 0x2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 9) 2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x86a [DataModel σ] (h : Cursor toolArgsCode origin s 0x86a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x87e else 0x86c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x87e else 0x86c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000086a) (jcc_rel8_effect_step 0x10000086a 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000086a) (jcc_rel8_effect_exact 0x10000086a 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x87e else pcAt 0x86c) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x86c (h : Cursor toolArgsCode origin s 0x86c) :
    ∃ t, Cursor toolArgsCode origin t 0x870 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 9 == 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x870
    (cmp_r64_imm8_effect_step 0x10000086c 0x49 0xf9 0x1 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000086c 0x49 0xf9 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 9) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x870 [DataModel σ] (h : Cursor toolArgsCode origin s 0x870) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x8ae else 0x872) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x8ae else 0x872)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000870) (jcc_rel8_effect_step 0x100000870 5 0x3c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000870) (jcc_rel8_effect_exact 0x100000870 5 0x3c) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x8ae else pcAt 0x872) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x872 (h : Cursor toolArgsCode origin s 0x872) :
    ∃ t, Cursor toolArgsCode origin t 0x877 ∧
      gpr t = setReg (gpr s) 2 (2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x877
    (mov_r32_imm32_effect_step 0x100000872 0xba (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x100000872 0xba (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x877 (h : Cursor toolArgsCode origin s 0x877) :
    ∃ t, Cursor toolArgsCode origin t 0x87a ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 1 == 46) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x87a
    (cmp_r8_imm8_effect_step 0x100000877 0xf9 0x2e (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x100000877 0xf9 0x2e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) 46 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x87a [DataModel σ] (h : Cursor toolArgsCode origin s 0x87a) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x8ae else 0x87c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x8ae else 0x87c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000087a) (jcc_rel8_effect_step 0x10000087a 5 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000087a) (jcc_rel8_effect_exact 0x10000087a 5 0x32) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x8ae else pcAt 0x87c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x87c [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x87c) :
    ∃ t, Cursor toolArgsCode origin t 0x8cb ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8cb
    (jmp_rel8_effect_step_data 0x10000087c 0x4d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x10000087c 0x4d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x87e (h : Cursor toolArgsCode origin s 0x87e) :
    ∃ t, Cursor toolArgsCode origin t 0x881 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 1 == 46) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x881
    (cmp_r8_imm8_effect_step 0x10000087e 0xf9 0x2e (by decide) (by decide) (by decide))
    (cmp_r8_imm8_effect_exact 0x10000087e 0xf9 0x2e (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) 46 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x881 [DataModel σ] (h : Cursor toolArgsCode origin s 0x881) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x8ae else 0x883) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x8ae else 0x883)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000881) (jcc_rel8_effect_step 0x100000881 5 0x2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000881) (jcc_rel8_effect_exact 0x100000881 5 0x2b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x8ae else pcAt 0x883) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x883 [DataModel σ] (h : Cursor toolArgsCode origin s 0x883) (rd : DataReadable s (gpr s 14 + 1) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x888 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 14 + 1) 8 == 46) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x888
    (cmp_m8_imm8_rex_effect_step_data 0x100000883 0x41 (by decide) (.base 14 (.d8 0x1)) (by decide) (by decide) (by decide) 0x2e)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000883 0x41 (by decide) (.base 14 (.d8 0x1)) (by decide) (by decide) (by decide) 0x2e)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 14 + 1) 8) 46 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x888 [DataModel σ] (h : Cursor toolArgsCode origin s 0x888) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x8ae else 0x88a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x8ae else 0x88a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000888) (jcc_rel8_effect_step 0x100000888 5 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000888) (jcc_rel8_effect_exact 0x100000888 5 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x8ae else pcAt 0x88a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x88a (h : Cursor toolArgsCode origin s 0x88a) :
    ∃ t, Cursor toolArgsCode origin t 0x88f ∧
      gpr t = setReg (gpr s) 2 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x88f
    (mov_r32_imm32_effect_step 0x10000088a 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000088a 0xba (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x88f (h : Cursor toolArgsCode origin s 0x88f) :
    ∃ t, Cursor toolArgsCode origin t 0x893 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 8).toNat < 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x893
    (cmp_r64_imm8_effect_step 0x10000088f 0x49 0xf8 0x6 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000088f 0x49 0xf8 0x6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) 6 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

private theorem x893 [DataModel σ] (h : Cursor toolArgsCode origin s 0x893) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 2 then 0x8cb else 0x895) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x8cb else 0x895)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000893) (jcc_rel8_effect_step 0x100000893 2 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000893) (jcc_rel8_effect_exact 0x100000893 2 0x36) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x8cb else pcAt 0x895) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x895 [DataModel σ] (h : Cursor toolArgsCode origin s 0x895) (rd : DataReadable s (gpr s 5 + (gpr s 8 <<< 0) + (-385#64)) 1) :
    ∃ t, Cursor toolArgsCode origin t 0x89e ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 5 + (gpr s 8 <<< 0) + (-385#64)) 8 == 47) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x89e
    (cmp_m8_imm8_rex_effect_step_data 0x100000895 0x42 (by decide) (.sib 5 (some 8) 0 (.d32 0xfffffe7f)) (by decide) (by decide) (by decide) 0x2f)
    (cmp_m8_imm8_rex_effect_exact_data 0x100000895 0x42 (by decide) (.sib 5 (some 8) 0 (.d32 0xfffffe7f)) (by decide) (by decide) (by decide) 0x2f)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (gpr s 8 <<< 0) + (-385#64)) 8) 47 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x89e (h : Cursor toolArgsCode origin s 0x89e) :
    ∃ t, Cursor toolArgsCode origin t 0x8a2 ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 + (-1#64)) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8a2
    (lea_r64_effect_step 0x10000089e 0x4d (by decide) 0 (.base 8 (.d8 0xff)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000089e 0x4d (by decide) 0 (.base 8 (.d8 0xff)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem x8a2 [DataModel σ] (h : Cursor toolArgsCode origin s 0x8a2) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x895 else 0x8a4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x895 else 0x8a4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008a2) (jcc_rel8_effect_step 0x1000008a2 5 0xf1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008a2) (jcc_rel8_effect_exact 0x1000008a2 5 0xf1) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x895 else pcAt 0x8a4) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8a4 (h : Cursor toolArgsCode origin s 0x8a4) :
    ∃ t, Cursor toolArgsCode origin t 0x8a9 ∧
      gpr t = setReg (gpr s) 2 (2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8a9
    (mov_r32_imm32_effect_step 0x1000008a4 0xba (by decide) 0x2)
    (mov_r32_imm32_effect_exact 0x1000008a4 0xba (by decide) 0x2)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x8a9 (h : Cursor toolArgsCode origin s 0x8a9) :
    ∃ t, Cursor toolArgsCode origin t 0x8ac ∧
      gpr t = setReg (gpr s) 12 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8ac
    (mov_r64_r64_effect_step 0x1000008a9 0x4d 0xc4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008a9 0x4d 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x8ac [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x8ac) :
    ∃ t, Cursor toolArgsCode origin t 0x8ce ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8ce
    (jmp_rel8_effect_step_data 0x1000008ac 0x20 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000008ac 0x20 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8ae (h : Cursor toolArgsCode origin s 0x8ae) :
    ∃ t, Cursor toolArgsCode origin t 0x8b3 ∧
      gpr t = setReg (gpr s) 2 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8b3
    (mov_r32_imm32_effect_step 0x1000008ae 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x1000008ae 0xba (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x8b3 (h : Cursor toolArgsCode origin s 0x8b3) :
    ∃ t, Cursor toolArgsCode origin t 0x8b7 ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 9).toNat ≤ 60) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8b7
    (cmp_r64_imm8_effect_step 0x1000008b3 0x49 0xf9 0x3c (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000008b3 0x49 0xf9 0x3c (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 9) 60 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x8b7 [DataModel σ] (h : Cursor toolArgsCode origin s 0x8b7) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 7 then 0x8cb else 0x8b9) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x8cb else 0x8b9)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008b7) (jcc_rel8_effect_step 0x1000008b7 7 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008b7) (jcc_rel8_effect_exact 0x1000008b7 7 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x8cb else pcAt 0x8b9) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8b9 (h : Cursor toolArgsCode origin s 0x8b9) :
    ∃ t, Cursor toolArgsCode origin t 0x8bc ∧
      gpr t = setReg (gpr s) 12 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8bc
    (mov_r64_r64_effect_step 0x1000008b9 0x4d 0xc4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008b9 0x4d 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x8bc (h : Cursor toolArgsCode origin s 0x8bc) :
    ∃ t, Cursor toolArgsCode origin t 0x8bf ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 - gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8bf
    (sub_r64_r64_effect_step 0x1000008bc 0x49 0xc4 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x1000008bc 0x49 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x8bf (h : Cursor toolArgsCode origin s 0x8bf) :
    ∃ t, Cursor toolArgsCode origin t 0x8c2 ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8c2
    (inc_r64_effect_step 0x1000008bf 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000008bf 0x49 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x8c2 (h : Cursor toolArgsCode origin s 0x8c2) :
    ∃ t, Cursor toolArgsCode origin t 0x8c9 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((gpr s 12).toNat ≤ 261) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8c9
    (cmp_r64_imm32_effect_step 0x1000008c2 0x49 0xfc 0x105 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x1000008c2 0x49 0xfc 0x105 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 12) 261 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x8c9 [DataModel σ] (h : Cursor toolArgsCode origin s 0x8c9) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 6 then 0x8df else 0x8cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 6 then 0x8df else 0x8cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008c9) (jcc_rel8_effect_step 0x1000008c9 6 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008c9) (jcc_rel8_effect_exact 0x1000008c9 6 0x14) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x8df else pcAt 0x8cb) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8cb (h : Cursor toolArgsCode origin s 0x8cb) :
    ∃ t, Cursor toolArgsCode origin t 0x8ce ∧
      gpr t = setReg (gpr s) 12 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8ce
    (mov_r64_r64_effect_step 0x1000008cb 0x4d 0xc4 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008cb 0x4d 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x8ce (h : Cursor toolArgsCode origin s 0x8ce) :
    ∃ t, Cursor toolArgsCode origin t 0x8d1 ∧
      gpr t = setReg (gpr s) 8 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8d1
    (mov_r64_r64_effect_step 0x1000008ce 0x4d 0xe0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008ce 0x4d 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem x8d1 (h : Cursor toolArgsCode origin s 0x8d1) :
    ∃ t, Cursor toolArgsCode origin t 0x8d4 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 2 &&& 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8d4
    (test_r8_imm8_low_effect_step 0x1000008d1 0xc2 0x1 (by decide) (by decide) (by decide))
    (test_r8_imm8_low_effect_exact 0x1000008d1 0xc2 0x1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

private theorem x8d4 [DataModel σ] (h : Cursor toolArgsCode origin s 0x8d4) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x825 else 0x8da) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x825 else 0x8da)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008d4) (jcc_rel32_effect_step 0x1000008d4 4 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008d4) (jcc_rel32_effect_exact 0x1000008d4 4 0xffffff4b) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x825 else pcAt 0x8da) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8da [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x8da) :
    ∃ t, Cursor toolArgsCode origin t 0x99a ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x99a
    (jmp_rel32_effect_step_data 0x1000008da 0xbb (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000008da 0xbb (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8df (h : Cursor toolArgsCode origin s 0x8df) :
    ∃ t, Cursor toolArgsCode origin t 0x8e2 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8e2
    (test_r64_r64_effect_step 0x1000008df 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000008df 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x8e2 [DataModel σ] (h : Cursor toolArgsCode origin s 0x8e2) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x90a else 0x8e4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x90a else 0x8e4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000008e2) (jcc_rel8_effect_step 0x1000008e2 4 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000008e2) (jcc_rel8_effect_exact 0x1000008e2 4 0x26) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x90a else pcAt 0x8e4) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8e4 [DataModel σ] (h : Binary.Site toolArgsCode s 0x8e4)
    (w : DataWritable s (gpr s 5 + (gpr s 8 <<< 0) + (-384#64)) 1) :
    ∃ t, PutBlock s t 0x8ed (gpr s 5 + (gpr s 8 <<< 0) + (-384#64)) (47#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x8ed w (47#8)
    (mov_m8_imm8_rex_effect_step_data 0x1000008e4 0x42 (by decide) (.sib 5 (some 8) 0 (.d32 0xfffffe80)) (by decide) (by decide) (by decide) 0x2f)
    (mov_m8_imm8_rex_effect_exact_data 0x1000008e4 0x42 (by decide) (.sib 5 (some 8) 0 (.d32 0xfffffe80)) (by decide) (by decide) (by decide) 0x2f)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

private theorem x8ed (h : Cursor toolArgsCode origin s 0x8ed) :
    ∃ t, Cursor toolArgsCode origin t 0x8f0 ∧
      gpr t = setReg (gpr s) 8 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8f0
    (inc_r64_effect_step 0x1000008ed 0x49 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000008ed 0x49 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem x8f0 (h : Cursor toolArgsCode origin s 0x8f0) :
    ∃ t, Cursor toolArgsCode origin t 0x8f4 ∧
      gpr t = setReg (gpr s) 7 (gpr s 8 + (gpr s 5 <<< 0) + 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8f4
    (lea_r64_effect_step 0x1000008f0 0x49 (by decide) 7 (.sib 8 (some 5) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000008f0 0x49 (by decide) 7 (.sib 8 (some 5) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x8f4 (h : Cursor toolArgsCode origin s 0x8f4) :
    ∃ t, Cursor toolArgsCode origin t 0x8fb ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + (-384#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8fb
    (add_r64_imm32_effect_step 0x1000008f4 0x48 0xc7 0xfffffe80 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x1000008f4 0x48 0xc7 0xfffffe80 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem x8fb (h : Cursor toolArgsCode origin s 0x8fb) :
    ∃ t, Cursor toolArgsCode origin t 0x8fe ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8fe
    (mov_r64_r64_effect_step 0x1000008fb 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008fb 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x8fe (h : Cursor toolArgsCode origin s 0x8fe) :
    ∃ t, Cursor toolArgsCode origin t 0x901 ∧
      gpr t = setReg (gpr s) 2 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x901
    (mov_r64_r64_effect_step 0x1000008fe 0x4c 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000008fe 0x4c 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x906 (h : Cursor toolArgsCode origin s 0x906) :
    ∃ t, Cursor toolArgsCode origin t 0x908 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x908
    (xor_r32_r32_effect_step 0x100000906 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100000906 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem x908 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x908) :
    ∃ t, Cursor toolArgsCode origin t 0x8ce ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8ce
    (jmp_rel8_effect_step_data 0x100000908 0xc4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000908 0xc4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x90a (h : Cursor toolArgsCode origin s 0x90a) :
    ∃ t, Cursor toolArgsCode origin t 0x90e ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 0 == (-4#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x90e
    (cmp_r64_imm8_effect_step 0x10000090a 0x48 0xf8 0xfc (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000090a 0x48 0xf8 0xfc (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (-4#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x90e [DataModel σ] (h : Cursor toolArgsCode origin s 0x90e) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x93d else 0x910) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x93d else 0x910)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000090e) (jcc_rel8_effect_step 0x10000090e 5 0x2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000090e) (jcc_rel8_effect_exact 0x10000090e 5 0x2d) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x93d else pcAt 0x910) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x910 (h : Cursor toolArgsCode origin s 0x910) :
    ∃ t, Cursor toolArgsCode origin t 0x915 ∧
      gpr t = setReg (gpr s) 2 (4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x915
    (mov_r32_imm32_effect_step 0x100000910 0xba (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100000910 0xba (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x915 (h : Cursor toolArgsCode origin s 0x915) :
    ∃ t, Cursor toolArgsCode origin t 0x918 ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x918
    (mov_r64_r64_effect_step 0x100000915 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000915 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x918 (h : Cursor toolArgsCode origin s 0x918) :
    ∃ t, Cursor toolArgsCode origin t 0x91f ∧
      gpr t = setReg (gpr s) 6 (0x1000032e8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x91f
    (lea_r64_effect_step 0x100000918 0x48 (by decide) 6 (.rip 0x29c9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000918 0x48 (by decide) 6 (.rip 0x29c9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x91f [DataModel σ] (h : Binary.Site toolArgsCode s 0x91f)
    (w : DataWritable s (gpr s 5 + (-80#64)) 8) :
    ∃ t, PutBlock s t 0x923 (gpr s 5 + (-80#64)) (gpr s 8) := by
  refine ToolsTrace.putBlock (n := 64) h 0x923 w (gpr s 8)
    (mov_m64_r64_effect_step_data 0x10000091f 0x4c (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x10000091f 0x4c (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x923 [DataModel σ] (h : Binary.Site toolArgsCode s 0x923)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, PutBlock s t 0x927 (gpr s 5 + (-72#64)) (gpr s 9) := by
  refine ToolsTrace.putBlock (n := 64) h 0x927 w (gpr s 9)
    (mov_m64_r64_effect_step_data 0x100000923 0x4c (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x100000923 0x4c (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

private theorem x92c [DataModel σ] (h : Cursor toolArgsCode origin s 0x92c) (rd : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x930 ∧
      gpr t = setReg (gpr s) 9 (memLoad s.external (gpr s 5 + (-72#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x930
    (mov_r64_m64_effect_step_data 0x10000092c 0x4c (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000092c 0x4c (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem x930 (h : Cursor toolArgsCode origin s 0x930) :
    ∃ t, Cursor toolArgsCode origin t 0x935 ∧
      gpr t = setReg (gpr s) 2 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x935
    (mov_r32_imm32_effect_step 0x100000930 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100000930 0xba (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x935 [DataModel σ] (h : Cursor toolArgsCode origin s 0x935) (rd : DataReadable s (gpr s 5 + (-80#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x939 ∧
      gpr t = setReg (gpr s) 8 (memLoad s.external (gpr s 5 + (-80#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x939
    (mov_r64_m64_effect_step_data 0x100000935 0x4c (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000935 0x4c (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem x939 (h : Cursor toolArgsCode origin s 0x939) :
    ∃ t, Cursor toolArgsCode origin t 0x93b ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x93b
    (test_r32_r32_effect_step 0x100000939 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000939 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x93b [DataModel σ] (h : Cursor toolArgsCode origin s 0x93b) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x8e4 else 0x93d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x8e4 else 0x93d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000093b) (jcc_rel8_effect_step 0x10000093b 4 0xa7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000093b) (jcc_rel8_effect_exact 0x10000093b 4 0xa7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x8e4 else pcAt 0x93d) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x93d (h : Cursor toolArgsCode origin s 0x93d) :
    ∃ t, Cursor toolArgsCode origin t 0x940 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x940
    (xor_r32_r32_rex_effect_step 0x10000093d 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000093d 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x940 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x940) :
    ∃ t, Cursor toolArgsCode origin t 0x8ce ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8ce
    (jmp_rel8_effect_step_data 0x100000940 0x8c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000940 0x8c (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x942 (h : Cursor toolArgsCode origin s 0x942) :
    ∃ t, Cursor toolArgsCode origin t 0x945 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x945
    (xor_r32_r32_rex_effect_step 0x100000942 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000942 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x945 (h : Cursor toolArgsCode origin s 0x945) :
    ∃ t, Cursor toolArgsCode origin t 0x948 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x948
    (test_r64_r64_effect_step 0x100000945 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000945 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x948 [DataModel σ] (h : Cursor toolArgsCode origin s 0x948) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 4 then 0x989 else 0x94a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x989 else 0x94a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000948) (jcc_rel8_effect_step 0x100000948 4 0x3f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000948) (jcc_rel8_effect_exact 0x100000948 4 0x3f) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x989 else pcAt 0x94a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x94a [DataModel σ] (h : Cursor toolArgsCode origin s 0x94a) (rd : DataReadable s (gpr s 5 + (-60#64)) 4) :
    ∃ t, Cursor toolArgsCode origin t 0x94e ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 5 + (-60#64)) 32 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x94e
    (cmp_m32_imm8_effect_step_data 0x10000094a (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x10000094a (.base 5 (.d8 0xc4)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-60#64)) 32) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x94e (h : Cursor toolArgsCode origin s 0x94e) :
    ∃ t, Cursor toolArgsCode origin t 0x951 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x951
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x10000094e 5 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x10000094e 5 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x951 (h : Cursor toolArgsCode origin s 0x951) :
    ∃ t, Cursor toolArgsCode origin t 0x955 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 8 == 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x955
    (cmp_r64_imm8_effect_step 0x100000951 0x49 0xf8 0x5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100000951 0x49 0xf8 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) 5 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x955 (h : Cursor toolArgsCode origin s 0x955) :
    ∃ t, Cursor toolArgsCode origin t 0x958 ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x958
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x100000955 4 0xc1 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x100000955 4 0xc1 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x958 (h : Cursor toolArgsCode origin s 0x958) :
    ∃ t, Cursor toolArgsCode origin t 0x95f ∧
      gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 8).toNat ≤ 255) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x95f
    (cmp_r64_imm32_effect_step 0x100000958 0x49 0xf8 0xff (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100000958 0x49 0xf8 0xff (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 8) 255 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

private theorem x95f [DataModel σ] (h : Cursor toolArgsCode origin s 0x95f) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 7 then 0x989 else 0x961) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x989 else 0x961)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000095f) (jcc_rel8_effect_step 0x10000095f 7 0x28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000095f) (jcc_rel8_effect_exact 0x10000095f 7 0x28) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x989 else pcAt 0x961) = _; cases cond s 7 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x961 (h : Cursor toolArgsCode origin s 0x961) :
    ∃ t, Cursor toolArgsCode origin t 0x963 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (octet s 0 &&& octet s 1) (gpr s 0)) ∧
      cond t 5 = !((octet s 0 &&& octet s 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x963
    (and_r8_r8_effect_step 0x100000961 0xc8 (by decide) (by decide) (by decide))
    (and_r8_r8_effect_exact 0x100000961 0xc8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

private theorem x963 [DataModel σ] (h : Cursor toolArgsCode origin s 0x963) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x989 else 0x965) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x989 else 0x965)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000963) (jcc_rel8_effect_step 0x100000963 5 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000963) (jcc_rel8_effect_exact 0x100000963 5 0x24) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x989 else pcAt 0x965) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x965 [DataModel σ] (h : Cursor toolArgsCode origin s 0x965) (rd : DataReadable s (gpr s 5 + (-88#64)) 8) :
    ∃ t, Cursor toolArgsCode origin t 0x969 ∧
      gpr t = setReg (gpr s) 14 (memLoad s.external (gpr s 5 + (-88#64)) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x969
    (mov_r64_m64_effect_step_data 0x100000965 0x4c (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100000965 0x4c (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem x969 (h : Cursor toolArgsCode origin s 0x969) :
    ∃ t, Cursor toolArgsCode origin t 0x96c ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x96c
    (mov_r64_r64_effect_step 0x100000969 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000969 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x96c (h : Cursor toolArgsCode origin s 0x96c) :
    ∃ t, Cursor toolArgsCode origin t 0x973 ∧
      gpr t = setReg (gpr s) 6 (gpr s 5 + (-384#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x973
    (lea_r64_effect_step 0x10000096c 0x48 (by decide) 6 (.base 5 (.d32 0xfffffe80)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000096c 0x48 (by decide) 6 (.base 5 (.d32 0xfffffe80)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem x973 (h : Cursor toolArgsCode origin s 0x973) :
    ∃ t, Cursor toolArgsCode origin t 0x976 ∧
      gpr t = setReg (gpr s) 2 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x976
    (mov_r64_r64_effect_step 0x100000973 0x4c 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000973 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem x976 (h : Cursor toolArgsCode origin s 0x976) :
    ∃ t, Cursor toolArgsCode origin t 0x979 ∧
      gpr t = setReg (gpr s) 15 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x979
    (mov_r64_r64_effect_step 0x100000976 0x4d 0xc7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000976 0x4d 0xc7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem x97e [DataModel σ] (h : Binary.Site toolArgsCode s 0x97e)
    (w : DataWritable s (gpr s 14 + (gpr s 15 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0x983 (gpr s 14 + (gpr s 15 <<< 0) + 0) (0#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x983 w (0#8)
    (mov_m8_imm8_rex_effect_step_data 0x10000097e 0x43 (by decide) (.sib 14 (some 15) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x10000097e 0x43 (by decide) (.sib 14 (some 15) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

private theorem x983 (h : Cursor toolArgsCode origin s 0x983) :
    ∃ t, Cursor toolArgsCode origin t 0x989 ∧
      gpr t = setReg (gpr s) 12 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x989
    (mov_r32_imm32_rex_effect_step 0x100000983 0x41 0xbc (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100000983 0x41 0xbc (by decide) (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem x989 (h : Cursor toolArgsCode origin s 0x989) :
    ∃ t, Cursor toolArgsCode origin t 0x98c ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 12 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x98c
    (test_r32_r32_rex_effect_step 0x100000989 0x45 0xe4 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000989 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 12 &&& dword s 12) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem x98c [DataModel σ] (h : Cursor toolArgsCode origin s 0x98c) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x769 else 0x992) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x769 else 0x992)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000098c) (jcc_rel32_effect_step 0x10000098c 5 0xfffffdd7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000098c) (jcc_rel32_effect_exact 0x10000098c 5 0xfffffdd7) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x769 else pcAt 0x992) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem clearPathFlag (h : Binary.Cursor toolArgsCode origin s 0x992) :
    ∃ t, Binary.Cursor toolArgsCode origin t 0x995 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := Binary.exec h 0x995
    (xor_r32_r32_rex_effect_step 0x100000992 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000992 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem jumpFieldTail [DataModel σ] [StackModel σ] (h : Binary.Cursor toolArgsCode origin s 0x995) :
    ∃ t, Binary.Cursor toolArgsCode origin t 0x77e ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := Binary.exec h 0x77e
    (jmp_rel32_effect_step_data 0x100000995 0xfffffde4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000995 0xfffffde4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem clearPathFlag_traced (h : Cursor toolArgsCode origin s 0x992) :
    ∃ t, Cursor toolArgsCode origin t 0x995 ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x995
    (xor_r32_r32_rex_effect_step 0x100000992 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000992 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem jumpFieldTail_traced [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x995) :
    ∃ t, Cursor toolArgsCode origin t 0x77e ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x77e
    (jmp_rel32_effect_step_data 0x100000995 0xfffffde4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100000995 0xfffffde4 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x99a (h : Cursor toolArgsCode origin s 0x99a) :
    ∃ t, Cursor toolArgsCode origin t 0x99d ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 ^^^ dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x99d
    (xor_r32_r32_rex_effect_step 0x10000099a 0x45 0xe4 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000099a 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

private theorem x99d (h : Cursor toolArgsCode origin s 0x99d) :
    ∃ t, Cursor toolArgsCode origin t 0x9a0 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 12 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9a0
    (test_r32_r32_rex_effect_step 0x10000099d 0x45 0xe4 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x10000099d 0x45 0xe4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 12 &&& dword s 12) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem x9a0 [DataModel σ] (h : Cursor toolArgsCode origin s 0x9a0) :
    ∃ t, Cursor toolArgsCode origin t (if cond s 5 then 0x769 else 0x9a6) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x769 else 0x9a6)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000009a0) (jcc_rel32_effect_step 0x1000009a0 5 0xfffffdc3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000009a0) (jcc_rel32_effect_exact 0x1000009a0 5 0xfffffdc3) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x769 else pcAt 0x9a6) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9a6 [DataModel σ] [StackModel σ] (h : Cursor toolArgsCode origin s 0x9a6) :
    ∃ t, Cursor toolArgsCode origin t 0x992 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x992
    (jmp_rel8_effect_step_data 0x1000009a6 0xea (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000009a6 0xea (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable {after : σ} {verdict : Word}
variable {c : Region} {i j k : Nat}
variable [DataModel σ] [StackModel σ]
variable {raw out xs : Bytes}
variable {x y : UInt8} {ys rest : Bytes}

def libSpill (s : X86.State σ) : σ := memStore s.external (pushAddr s) (gpr s 5)

structure LibMemory (c : Region) (s : X86.State σ) (m : σ) : Prop where
  code : ∀ t : X86.State σ, t.external = m → CodeIn c.code t
  slot : ∀ t : X86.State σ, t.external = m →
    DataReadable t (pushAddr s) 8 ∧ memLoad t.external (pushAddr s) 64 = gpr s 5 ∧
    DataReadable t (stackPtr s) 8 ∧ memLoad t.external (stackPtr s) 64 = stackTop s
  target : (stackTop s).toNat < memoryLimit σ

structure LibLayout (c : Region) (s : X86.State σ) : Prop extends LibMemory c s (libSpill s) where
  room : DataWritable s (pushAddr s) 8

def libFixed : List Reg := [3,4,12,13,14,15]

structure LibAt (c : Region) (s t : X86.State σ) (i : Nat) (m : σ) : Prop
    extends Binary.Site c t i where
  path : LocalPath c s t
  mem : t.external = m
  sp : stackPtr t = pushAddr s
  saved : ∀ j ∈ ([3,12,13,14,15] : List Reg), gpr t j = gpr s j

omit [StackModel σ] [DataModel σ] in
theorem LibAt.move (h : LibAt c s t i after) (p : Cursor c t u j)
    (eq : ∀ r ∈ libFixed, gpr u r = gpr t r) : LibAt c s u j after := by
  refine ⟨p.toSite,h.path.join p.route,p.mem.trans h.mem,(eq 4 (by decide)).trans h.sp,?_⟩
  intro r hr
  have incl : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ∈ libFixed := by decide
  exact (eq r (incl r hr)).trans (h.saved r hr)

theorem libEnter (h : Binary.Site c s i) (l : LibLayout c s) (next pc : Nat)
    (mov : ∀ {a : X86.State σ}, Cursor c a a next →
      ∃ b, Cursor c a b pc ∧ gpr b = setReg (gpr a) 5 (gpr a 4))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x55])
    (dest : pcAt i + 1 = pcAt next)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : ToolsTrace.EncodingAt i [0x55] := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i next := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .save := by kernel_rfl) :
    ∃ t, LibAt c s t pc (libSpill s) ∧ ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
  obtain ⟨a,w⟩ := ToolsTrace.pushReg h l.room next 5 1
    (push_r64_effect_step_data (pcAt i) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt i) 0x55 (by decide)) base bytes dest raw flow access
  have site : Binary.Site c a next := ⟨w.ready,w.rip,h.wide,l.code a w.mem⟩
  obtain ⟨t,p,g⟩ := mov site.tracked
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
    intro r n m; rw [g,setReg,ite_eq_right m]; exact w.keep r (by simpa using n)
  refine ⟨t,⟨p.toSite,.cons (by rw [Member,h.rip]; exact range) w.trace p.route,
    p.mem.trans w.mem,?_,?_⟩,keep⟩
  · change gpr t 4 = _; rw [g]; exact w.sp
  · intro r hr
    have free : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ≠ 4 ∧ x ≠ 5 := by decide
    exact keep r (free r hr).1 (free r hr).2

theorem libLeave (h : LibAt c s t i after) (l : LibMemory c s after) (j : Nat)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x5d])
    (dest : pcAt i + 1 = pcAt j)
    (retBase : pcAt c.base + BitVec.ofNat 64 (j-c.base) = pcAt j)
    (retByte : (c.bytes.drop (j-c.base)).take 1 = [0xc3])
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (last : (pcAt c.base).toNat ≤ (pcAt j).toNat ∧
      (pcAt j).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : ToolsTrace.EncodingAt i [0x5d] := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (rawRet : ToolsTrace.EncodingAt j [0xc3] := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : JobChannel.HTTPS.Agent.ToolsTrace.operandAt i = .take := by kernel_rfl)
    (retAccess : JobChannel.HTTPS.Agent.ToolsTrace.operandAt j = .ret := by kernel_rfl) :
    ∃ u, TracedReturned c s u after (gpr t 0) := by
  obtain ⟨slot,val,ra,tar⟩ := l.slot t h.mem
  have top : stackTop t = gpr s 5 := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  obtain ⟨d,rd,ip,pop⟩ := ToolsTrace.popReg h.toSite (by rw [h.sp]; exact slot) j 5 1
    (pop_r64_effect_step_data (pcAt i) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt i) 0x5d (by decide)) base bytes dest raw flow access
  have sp : stackPtr d = stackPtr s := by rw [pop.rsp,h.sp,pushAddr]; exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop s := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,sp,tar]
  have ds : Binary.Site c d j := ⟨rd,ip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩
  obtain ⟨u,r⟩ := ToolsTrace.ret ds (by rw [sp]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact l.target) retBase retByte rawRet retAccess
  have m : Member c t := by rw [Member,h.rip]; exact range
  have z : Member c d := by rw [Member,ip]; exact last
  have path := h.path.join (.cons m pop.trace (.nil _))
  refine ⟨u,⟨.start (path.forget.join (.cons z r.step (.nil _))),
    fun zero => .start (path.join (.cons z (r.trace zero) (.nil _)))⟩,r.rip.trans target,r.ready,by rw [r.rsp,sp],r.mem.trans (pop.mem.trans h.mem),
    ?_,(r.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩
  intro x hx
  obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧
    (j = 5 ∨ j ∈ ([3,12,13,14,15] : List Reg)) by decide) x hx
  rw [r.keep x (by simpa using notsp)]
  by_cases isbp : x = 5
  · subst x; exact pop.set.trans top
  · rw [pop.keep x (by simp; exact ⟨notsp,isbp⟩),h.saved x (other.resolve_left isbp)]

omit [StackModel σ] [DataModel σ] in
private theorem LibAt.scratch (h : LibAt c s t i after) (p : Cursor c t u j)
    (eq : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 8 → gpr u r = gpr t r) :
    LibAt c s u j after := by
  apply h.move p
  intro r hr
  simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with a | a | a | a | a | a <;> subst r <;> apply eq <;> decide

structure CStringAt (t : X86.State σ) (a : Word) (xs : Bytes) : Prop where
  src : ByteSource t a (xs ++ [0])
  clean : 0 ∉ xs

omit [StackModel σ] in
private theorem CStringAt.move {a : Word} (h : CStringAt t a xs) (eq : u.external = t.external) :
    CStringAt u a xs := ⟨sameBytes h.src eq,h.clean⟩

omit [StackModel σ] in
private theorem CStringAt.next {a : Word} (h : CStringAt t a (x::xs)) (eq : u.external = t.external) :
    CStringAt u (a+1) xs :=
  ⟨sameBytes (h.src.cut (d := [x]) (raw := xs ++ [0])) eq,
    fun e => h.clean (List.mem_cons_of_mem _ e)⟩

omit [StackModel σ] in
private theorem CStringAt.byte {a : Word} (h : CStringAt t a xs) : DataReadable t (a+0) 1 ∧
    memLoad t.external (a+0) 8 = (xs.headD 0).toBitVec := by
  refine ⟨h.src.read 0 (by simp),?_⟩
  have v := resident8 h.src.data 0 (by simp)
  cases xs <;> exact v

omit [Bindings] in
private theorem byteEq : ∀ b : UInt8, (b.toBitVec == 0) = decide (b = 0) := by decide

omit [StackModel σ] in
private theorem strlenLoop (h : LibAt strlenCode s t 0xf80 (libSpill s))
    (src : CStringAt t (bump (gpr t 7) k) xs) (idx : gpr t 0 + 1 = BitVec.ofNat 64 k) :
    ∃ u, LibAt strlenCode s u 0xf8b (libSpill s) ∧ gpr u 0 = BitVec.ofNat 64 (k+xs.length) := by
  induction xs generalizing k t
  all_goals
    have addr : gpr t 7 + (gpr t 0 <<< 0) + 1 = bump (gpr t 7) k + 0 := by
      rw [BitVec.shiftLeft_zero,BitVec.add_assoc,idx,bump]; exact (BitVec.add_zero _).symm
    obtain ⟨a,pa,ga,fa⟩ := xf80 h.toSite.tracked (by rw [addr]; exact src.byte.1)
    obtain ⟨b,pb,gb,fb⟩ := xf85 pa
    obtain ⟨d,pd,gd⟩ := xf89 pb
    have hd := h.scratch pd (by intro r ne _ _ _ _; rw [gd,gb,ga,setReg,ite_eq_right ne])
    have count : gpr d 0 = BitVec.ofNat 64 k := by rw [gd,gb,ga,idx]; rfl
    rw [fb,fa,addr,src.byte.2,byteEq] at hd
    first
    | exact ⟨d,hd,count⟩
    | rename_i b' ys ih
      have nz : b' ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,decide_eq_false nz] at hd
      have next : CStringAt d (bump (gpr d 7) (k+1)) ys := by
        rw [gd,gb,ga,bump_add]
        exact src.next pd.mem
      obtain ⟨u,hu,v⟩ := ih hd next (by rw [count,BitVec.ofNat_add]; rfl)
      rw [List.length_cons,show k + (ys.length + 1) = k+1+ys.length by omega]
      exact ⟨u,hu,v⟩

theorem strlen_ret_traced (h : Binary.Site strlenCode s 0xf70) (l : LibLayout strlenCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s → CStringAt t (gpr s 7) xs) :
    ∃ u, TracedReturned strlenCode s u (libSpill s) (BitVec.ofNat 64 xs.length) := by
  obtain ⟨a,ha,keep⟩ := libEnter h l 0xf71 0xf74 (fun p => xf71 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := xf74 ha.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xf7b pb
  have hd := ha.scratch pd (by intro r n _ _ _ _; rw [gd,gb,setReg,ite_eq_right n])
  have ptr : gpr d 7 = gpr s 7 := by rw [gd,gb]; exact keep 7 (by decide) (by decide)
  obtain ⟨e,he,val⟩ := strlenLoop (k := 0) (xs := xs) hd
    (by rw [bump_zero,ptr]; exact src d hd.mem) (by rw [gd,gb]; change -1#64 + 1 = 0#64; decide)
  obtain ⟨u,hu⟩ := libLeave he l.toLibMemory 0xf8c rfl rfl rfl rfl rfl
  rw [val,Nat.zero_add] at hu
  exact ⟨u,hu⟩

theorem strlen_ret (h : Binary.Site strlenCode s 0xf70) (l : LibLayout strlenCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s → CStringAt t (gpr s 7) xs) :
    ∃ u, Returned strlenCode s u (libSpill s) (BitVec.ofNat 64 xs.length) := by
  obtain ⟨u,r⟩ := strlen_ret_traced h l src
  exact ⟨u,r.forget⟩

omit [Bindings] in
private theorem subByte (x y : UInt8) :
    word32 x.toNat - word32 y.toNat = 0 ↔ x = y := by
  constructor
  · intro eq
    have q := BitVec.sub_add_cancel (word32 x.toNat) (word32 y.toNat)
    rw [eq] at q
    have same : word32 x.toNat = word32 y.toNat := q.symm.trans (BitVec.zero_add _)
    have e := congrArg BitVec.toNat same
    rw [natWord32 (by have := x.toNat_lt; omega),natWord32 (by have := y.toNat_lt; omega)] at e
    exact UInt8.toNat_inj.mp e
  · intro e; subst y; exact BitVec.sub_self _

omit [Bindings] in
theorem octetEq (x y : UInt8) : (x.toBitVec == y.toBitVec) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun e => UInt8.toNat_inj.mp (congrArg BitVec.toNat e),fun e => by rw [e]⟩

def CompareResult (c : Region) (s : X86.State σ) (xs ys : Bytes) : Prop :=
  ∃ u r, Returned c s u (libSpill s) ((r : BitVec 32).setWidth 64) ∧ (r = 0 ↔ xs = ys)

def TracedCompareResult (c : Region) (s : X86.State σ) (xs ys : Bytes) : Prop :=
  ∃ u r, TracedReturned c s u (libSpill s) ((r : BitVec 32).setWidth 64) ∧ (r = 0 ↔ xs = ys)

private theorem strcmpFinish (l : LibLayout strcmpCode s) (h : LibAt strcmpCode s t 0xfb1 (libSpill s))
    (byte : octet t 0 = x.toBitVec) (src : CStringAt t (gpr t 6) ys)
    (test : x = ys.headD 0 ↔ xs = ys) : TracedCompareResult strcmpCode s xs ys := by
  obtain ⟨a,pa,ga⟩ := xfb1 h.toSite.tracked
  have y : CStringAt a (gpr a 6) ys := by rw [ga]; exact src.move pa.mem
  obtain ⟨b,pb,gb⟩ := xfb4 pa y.byte.1
  obtain ⟨d,pd,gd⟩ := xfb7 pb
  have hd := h.scratch pd (by
    intro r n m _ _ _; rw [gd,gb,ga]; simp only [setReg,ite_eq_right n,ite_eq_right m])
  have v : dword b 0 = word32 x.toNat := by rw [dword,gb,ga,byte]; exact byte32 _
  have w : dword b 1 = word32 (ys.headD 0).toNat := by rw [dword,gb,y.byte.2]; exact byte32 _
  obtain ⟨u,hu⟩ := libLeave hd l.toLibMemory 0xfba rfl rfl rfl rfl rfl
  rw [gd,v,w] at hu
  exact ⟨u,word32 x.toNat - word32 (ys.headD 0).toNat,hu,(subByte ..).trans test⟩

private theorem strcmpEmpty (l : LibLayout strcmpCode s)
    (h : LibAt strcmpCode s t 0xfb1 (libSpill s))
    (byte : octet t 0 = 0) (src : CStringAt t (gpr t 6) ys) :
    TracedCompareResult strcmpCode s [] ys := by
  apply strcmpFinish l h (x := 0) byte src
  cases ys with
  | nil => simp
  | cons y ys =>
    have ne : (0 : UInt8) ≠ y := fun e => src.clean (List.mem_cons.mpr (.inl e))
    simp [ne]

private theorem strcmpLoop (l : LibLayout strcmpCode s)
    (h : LibAt strcmpCode s t 0xfa0 (libSpill s)) (byte : octet t 0 = x.toBitVec)
    (nz : x ≠ 0) (left : CStringAt t (gpr t 7) xs) (right : CStringAt t (gpr t 6) ys) :
    TracedCompareResult strcmpCode s (x::xs) ys := by
  induction xs generalizing x t ys
  all_goals
    obtain ⟨a,pa,ga,fa⟩ := xfa0 h.toSite.tracked right.byte.1
    obtain ⟨b,pb,gb⟩ := xfa2 pa
    rw [fa,byte,right.byte.2,octetEq] at pb
    by_cases matchByte : x = ys.headD 0
    case neg =>
      rw [decide_eq_false matchByte] at pb
      have hb := h.scratch pb (by intro r _ _ _ _ _; rw [gb,ga])
      apply strcmpFinish l hb (x := x) (by rw [octet,gb,ga]; exact byte)
        (by rw [gb,ga]; exact right.move pb.mem)
      constructor
      · intro eq; contradiction
      · intro eq; rw [← eq]; rfl
    rw [decide_eq_true matchByte] at pb
    cases ys with
    | nil => exact (nz matchByte).elim
    | cons y ys =>
      rw [List.headD_cons] at matchByte
      subst y
      obtain ⟨d,pd,gd⟩ := xfa4 pb
      have lhs := left.move pd.mem
      have addr : gpr d 7 = gpr t 7 := by rw [gd,gb,ga]; rfl
      rw [← addr] at lhs
      have atLeft := lhs
      obtain ⟨e,pe,ge⟩ := xfa7 pd atLeft.byte.1
      obtain ⟨f,pf,gf⟩ := xfaa pe
      obtain ⟨g,pg,gg,fg⟩ := xfad pf
      obtain ⟨u,pu,gu⟩ := xfaf pg
      have hu := h.scratch pu (by
        intro r a0 _ a6 a7 _
        rw [gu,gg,gf,ge,gd,gb,ga]
        simp only [setReg,ite_eq_right a0,ite_eq_right a6,ite_eq_right a7])
      have rhs : CStringAt u (gpr u 6) ys := by
        rw [gu,gg,gf,ge,gd,gb,ga]; exact right.next pu.mem
      have loaded : octet f 0 = memLoad d.external (gpr d 7 + 0) 8 := by
        rw [octet,gf,ge]; exact octet_wide _
      have readVal := loaded.trans atLeft.byte.2
      have next : octet u 0 = octet f 0 := by rw [octet,gu,gg]; rfl
      rw [fg,readVal,byteEq] at hu
      rw [readVal] at next
      simp only [TracedCompareResult,List.cons.injEq,true_and]
      first
      | exact strcmpEmpty l hu next rhs
      | rename_i z tail ih
        have clean : z ≠ 0 := fun e => left.clean (List.mem_cons.mpr (.inl e.symm))
        rw [List.headD_cons,decide_eq_false clean] at hu
        have src : CStringAt u (gpr u 7) tail := by
          rw [gu,gg,gf,ge,gd,gb,ga]; exact left.next pu.mem
        exact ih hu next clean src rhs

theorem strcmp_ret_traced (h : Binary.Site strcmpCode s 0xf90) (l : LibLayout strcmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      CStringAt t (gpr s 7) xs ∧ CStringAt t (gpr s 6) ys) :
    TracedCompareResult strcmpCode s xs ys := by
  obtain ⟨a,ha,keep⟩ := libEnter h l 0xf91 0xf94 (fun p => xf91 p) rfl rfl rfl
  obtain ⟨left,right⟩ := src a ha.mem
  rw [← keep 7 (by decide) (by decide)] at left
  rw [← keep 6 (by decide) (by decide)] at right
  obtain ⟨b,pb,gb⟩ := xf94 ha.toSite.tracked left.byte.1
  obtain ⟨d,pd,gd,fd⟩ := xf97 pb
  obtain ⟨e,pe,ge⟩ := xf99 pd
  have byte : octet b 0 = (xs.headD 0).toBitVec := by rw [octet,gb,left.byte.2]; exact octet_wide _
  rw [fd,byte,byteEq] at pe
  cases xs with
  | nil =>
    have he := ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n])
    exact strcmpEmpty l he (by rw [octet,ge,gd]; exact byte)
      (by rw [ge,gd,gb]; exact right.move pe.mem)
  | cons x xs =>
    have nz : x ≠ 0 := fun e => left.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pe
    obtain ⟨f,pf,gf⟩ := xf9b pe
    obtain ⟨g,pg,gg⟩ := xf9e pf
    have hg := ha.scratch pg (by
      intro r n _ _ q _; rw [gg,gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right q])
    exact strcmpLoop l hg (by rw [octet,gg,gf,ge,gd]; exact byte) nz
      (by rw [gg,gf,ge,gd,gb]; exact left.next pg.mem)
      (by rw [gg,gf,ge,gd,gb]; exact right.move pg.mem)

theorem strcmp_ret (h : Binary.Site strcmpCode s 0xf90) (l : LibLayout strcmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      CStringAt t (gpr s 7) xs ∧ CStringAt t (gpr s 6) ys) :
    CompareResult strcmpCode s xs ys := by
  obtain ⟨u,r,z,v⟩ := strcmp_ret_traced h l src
  exact ⟨u,r,z.forget,v⟩

omit [Bindings] in
private theorem countCompare {i j : Nat} (low : i ≤ j) (small : j < 2^64) :
    (BitVec.ofNat 64 j == BitVec.ofNat 64 i) = decide (j = i) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have q := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega)] at q
    exact q
  · intro eq; rw [eq]

omit [Bindings] in
theorem countNonzero {i : Nat} (nz : 0 < i) (small : i < 2^64) :
    (BitVec.ofNat 64 i == 0) = false := by
  have q := countCompare (i := 0) (Nat.zero_le i) small
  rw [decide_eq_false (by omega)] at q; exact q

omit [StackModel σ] in
theorem readFirst {a : Word} (h : ByteSource t a (x::xs)) :
    DataReadable t (a+0) 1 ∧ memLoad t.external (a+0) 8 = x.toBitVec :=
  ⟨h.read 0 (by simp),resident8 h.data 0 (by simp)⟩

private theorem memcmpEnd (l : LibLayout memcmpCode s) (h : LibAt memcmpCode s t 0xf66 (libSpill s)) :
    TracedCompareResult memcmpCode s [] [] := by
  obtain ⟨a,pa,ga⟩ := xf66 h.toSite.tracked
  have ha := h.scratch pa (by intro r n _ _ _ _; rw [ga,setReg,ite_eq_right n])
  obtain ⟨u,hu⟩ := libLeave ha l.toLibMemory 0xf69 rfl rfl rfl rfl rfl
  rw [ga,BitVec.xor_self] at hu
  exact ⟨u,0,hu,by simp⟩

private theorem memcmpLoop (l : LibLayout memcmpCode s)
    (h : LibAt memcmpCode s t (if xs = [] then 0xf66 else 0xf50) (libSpill s))
    (left : ByteSource t (bump (gpr t 7) k) xs) (right : ByteSource t (bump (gpr t 6) k) ys)
    (idx : xs ≠ [] → gpr t 1 = BitVec.ofNat 64 k)
    (len : gpr t 2 = BitVec.ofNat 64 (k+xs.length))
    (small : k + xs.length < 2^64) (eq : xs.length = ys.length) :
    TracedCompareResult memcmpCode s xs ys := by
  induction xs generalizing k t ys with
  | nil =>
    have empty : ys = [] := by simpa using eq.symm
    subst ys; exact memcmpEnd l h
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at eq
      rw [List.length_cons] at small len
      rw [ite_eq_right (by simp)] at h
      specialize idx (by simp)
      have ptr : gpr t 7 + (gpr t 1 <<< 0) + 0 = bump (gpr t 7) k + 0 := by
        rw [BitVec.shiftLeft_zero,idx]; rfl
      obtain ⟨a,pa,ga⟩ := xf50 h.toSite.tracked (by rw [ptr]; exact (readFirst left).1)
      have ptr' : gpr a 6 + (gpr a 1 <<< 0) + 0 = bump (gpr t 6) k + 0 := by
        rw [BitVec.shiftLeft_zero,ga]
        change gpr t 6 + gpr t 1 + 0 = _
        rw [idx]; rfl
      have src := readFirst (sameBytes right pa.mem)
      obtain ⟨b,pb,gb⟩ := xf54 pa (by rw [ptr']; exact src.1)
      obtain ⟨d,pd,gd,fd⟩ := xf59 pb
      obtain ⟨e,pe,ge⟩ := xf5c pd
      have xval : gpr b 0 = x.toBitVec.setWidth 64 := by rw [gb,ga,ptr,(readFirst left).2]; rfl
      have yval : gpr b 8 = y.toBitVec.setWidth 64 := by rw [gb,ptr',src.2]; rfl
      rw [fd,octet,octet,xval,yval,octet_wide,octet_wide,octetEq] at pe
      by_cases same : x = y
      · subst y
        rw [decide_eq_true rfl] at pe
        obtain ⟨f,pf,gf⟩ := xf5e pe
        obtain ⟨g,pg,gg,fg⟩ := xf61 pf
        obtain ⟨u,pu,gu⟩ := xf64 pg
        have count : gpr f 2 = BitVec.ofNat 64 (k+1+xs.length) := by
          rw [gf,ge,gd,gb,ga,show k+1+xs.length = k+(xs.length+1) by omega]; exact len
        have next : gpr f 1 = BitVec.ofNat 64 (k+1) := by
          rw [gf,ge,gd,gb,ga,BitVec.ofNat_add]; exact congrArg (· + (1 : Word)) idx
        have step : (if cond g 5 then 0xf50 else 0xf66 : Nat) =
            if xs = [] then 0xf66 else 0xf50 := by
          rw [fg,count,next,countCompare (by omega) (by omega)]
          cases xs with
          | nil => simp
          | cons => simp
        rw [step] at pu
        have hu := h.scratch pu (by
          intro r n0 n1 _ _ n8
          rw [gu,gg,gf,ge,gd,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n1,ite_eq_right n8])
        have lhs : ByteSource u (bump (gpr u 7) (k+1)) xs := by
          rw [gu,gg,gf,ge,gd,gb,ga,bump_add]
          exact sameBytes (left.cut (d := [x]) (raw := xs)) pu.mem
        have rhs : ByteSource u (bump (gpr u 6) (k+1)) ys := by
          rw [gu,gg,gf,ge,gd,gb,ga,bump_add]
          exact sameBytes (right.cut (d := [x]) (raw := ys)) pu.mem
        have go := ih hu lhs rhs (by intro _; rw [gu,gg,next]) (by rw [gu,gg,count]) (by omega) eq
        simpa only [TracedCompareResult,List.cons.injEq,true_and] using go
      rw [decide_eq_false same] at pe
      obtain ⟨f,pf,gf⟩ := xf6a pe
      have hf := h.scratch pf (by
        intro r n0 _ _ _ n8
        rw [gf,ge,gd,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n8])
      obtain ⟨u,hu⟩ := libLeave hf l.toLibMemory 0xf6e rfl rfl rfl rfl rfl
      have a0 : dword e 0 = word32 x.toNat := by rw [dword,ge,gd,xval,byte32]
      have a8 : dword e 8 = word32 y.toNat := by rw [dword,ge,gd,yval,byte32]
      rw [gf,a0,a8] at hu
      exact ⟨u,word32 x.toNat - word32 y.toNat,hu,by rw [subByte]; simp [same]⟩

theorem memcmp_ret_traced (h : Binary.Site memcmpCode s 0xf40) (l : LibLayout memcmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      ByteSource t (gpr s 7) xs ∧ ByteSource t (gpr s 6) ys)
    (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) (eq : xs.length = ys.length) :
    TracedCompareResult memcmpCode s xs ys := by
  obtain ⟨a,ha,keep⟩ := libEnter h l 0xf41 0xf44 (fun p => xf41 p) rfl rfl rfl
  obtain ⟨b,pb,gb,fb⟩ := xf44 ha.toSite.tracked
  obtain ⟨d,pd,gd⟩ := xf47 pb
  rw [fb,keep 2 (by decide) (by decide),len] at pd
  by_cases empty : xs = []
  · subst xs
    have nil : ys = [] := by simpa using eq.symm
    subst ys
    exact memcmpEnd l (ha.scratch pd (by intro r _ _ _ _ _; rw [gd,gb]))
  rw [countNonzero (List.length_pos_iff.mpr empty) small] at pd
  obtain ⟨e,pe,ge⟩ := xf49 pd
  obtain ⟨f,pf,gf⟩ := xf4b pe
  have hf := ha.scratch pf (by intro r _ n _ _ _; rw [gf,ge,gd,gb,setReg,ite_eq_right n])
  obtain ⟨left,right⟩ := src f hf.mem
  refine memcmpLoop (k := 0) (t := f) l ?_ ?_ ?_ ?_ ?_ ?_ eq
  · rw [ite_eq_right empty]; exact hf
  · rw [bump_zero,gf,ge,gd,gb]; rw [← keep 7 (by decide) (by decide)] at left; exact left
  · rw [bump_zero,gf,ge,gd,gb]; rw [← keep 6 (by decide) (by decide)] at right; exact right
  · intro _; rw [gf,ge,BitVec.xor_self]; rfl
  · rw [gf,ge,gd,gb,Nat.zero_add]; exact (keep 2 (by decide) (by decide)).trans len
  · omega

theorem memcmp_ret (h : Binary.Site memcmpCode s 0xf40) (l : LibLayout memcmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      ByteSource t (gpr s 7) xs ∧ ByteSource t (gpr s 6) ys)
    (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) (eq : xs.length = ys.length) :
    CompareResult memcmpCode s xs ys := by
  obtain ⟨u,r,z,v⟩ := memcmp_ret_traced h l src len small eq
  exact ⟨u,r,z.forget,v⟩

def writePrefix (s : X86.State σ) (xs : Bytes) : Nat → σ
  | 0 => libSpill s
  | n+1 => memStore (writePrefix s xs n) (bump (gpr s 7) n) (xs[n]?.getD 0).toBitVec

structure WriteLayout (c : Region) (s : X86.State σ) (xs : Bytes) : Prop extends LibLayout c s where
  text : ∀ i, i ≤ xs.length → ∀ t : X86.State σ, t.external = writePrefix s xs i → CodeIn c.code t
  write : ∀ i, i < xs.length → ∀ t : X86.State σ, t.external = writePrefix s xs i →
    DataWritable t (bump (gpr s 7) i) 1
  finish : LibMemory c s (writePrefix s xs xs.length)

def CopyInput (s : X86.State σ) (xs : Bytes) : Prop :=
  ∀ i, i < xs.length → ∀ t : X86.State σ, t.external = writePrefix s xs i →
    DataReadable t (bump (gpr s 6) i) 1 ∧
    memLoad t.external (bump (gpr s 6) i) 8 = (xs[i]?.getD 0).toBitVec

private structure WriteAt (c : Region) (s t : X86.State σ) (xs : Bytes) (i k : Nat) : Prop
    extends LibAt c s t i (writePrefix s xs k) where
  dest : gpr t 0 = gpr s 7
  src : gpr t 6 = gpr s 6
  idx : gpr t 1 = BitVec.ofNat 64 k
  len : gpr t 2 = BitVec.ofNat 64 xs.length

omit [StackModel σ] in
private theorem WriteAt.put {r : Reg} (h : WriteAt c s t xs i k)
    (l : WriteLayout c s xs) (lt : k < xs.length)
    (byte : octet t r = (xs[k]?.getD 0).toBitVec)
    (store : Binary.Site c t i → DataWritable t (gpr t 0 + (gpr t 1 <<< 0) + 0) 1 →
      ∃ a, PutBlock t a j (gpr t 0 + (gpr t 1 <<< 0) + 0) (octet t r))
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, LibAt c s u j (writePrefix s xs (k+1)) ∧ gpr u = gpr t := by
  have addr : gpr t 0 + (gpr t 1 <<< 0) + 0 = bump (gpr s 7) k := by
    rw [h.dest,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨u,w⟩ := store h.toSite (by rw [addr]; exact l.write k lt t h.mem)
  have mem : u.external = writePrefix s xs (k+1) := by
    rw [w.mem,addr,byte,h.mem,writePrefix]
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,l.text (k+1) lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.trace (.nil _)),mem,?_,?_⟩,w.regs⟩
  · change gpr u 4 = _; rw [w.regs]; exact h.sp
  · rw [w.regs]; exact h.saved

omit [StackModel σ] [DataModel σ] in
private theorem writeLoop {entry last : Nat}
    (one : ∀ {a : X86.State σ} {q : Nat}, WriteAt c s a xs entry q → q < xs.length →
      ∃ b, WriteAt c s b xs (if q+1 = xs.length then last else entry) (q+1))
    (h : WriteAt c s t xs entry k) (lt : k < xs.length) :
    ∃ u, LibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
  suffices go : ∀ n q, q+n+1 = xs.length → ∀ a, WriteAt c s a xs entry q →
      ∃ u, LibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 from
    go (xs.length-k-1) k (by omega) t h
  intro n
  induction n with
  | zero =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_left (by omega)] at hb
    exact ⟨b,by rw [← len]; exact hb.toLibAt,hb.dest⟩
  | succ n ih =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_right (by omega)] at hb
    exact ih (q+1) (by omega) b hb

omit [Bindings] in
private theorem copyBranch {n k : Nat} (lt : k < n) (small : n < 2^64) (first last : Nat) :
    (if !(BitVec.ofNat 64 n == BitVec.ofNat 64 k + 1) then first else last) =
      if k+1 = n then last else first := by
  rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k+1) by rw [BitVec.ofNat_add]; rfl,
    countCompare lt small]
  by_cases ok : k+1 = n
  · rw [decide_eq_true ok.symm,ite_eq_left ok]; rfl
  · rw [decide_eq_false (Ne.symm ok),ite_eq_right ok]; rfl

omit [StackModel σ] in
private theorem memcpyStep (l : WriteLayout memcpyCode s xs) (input : CopyInput s xs)
    (small : xs.length < 2^64) (h : WriteAt memcpyCode s t xs 0xf00 k) (lt : k < xs.length) :
    ∃ u, WriteAt memcpyCode s u xs (if k+1 = xs.length then 0xf10 else 0xf00) (k+1) := by
  obtain ⟨rd,val⟩ := input k lt t h.mem
  have ptr : gpr t 6 + (gpr t 1 <<< 0) + 0 = bump (gpr s 6) k := by
    rw [h.src,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := xf00 h.toSite.tracked (by rw [ptr]; exact rd)
  have ha : WriteAt memcpyCode s a xs 0xf04 k := by
    refine ⟨h.toLibAt.scratch pa ?_,?_,?_,?_,?_⟩
    · intro r _ _ _ n _; rw [ga,setReg,ite_eq_right n]
    · rw [ga]; exact h.dest
    · rw [ga]; exact h.src
    · rw [ga]; exact h.idx
    · rw [ga]; exact h.len
  have byte : octet a 7 = (xs[k]?.getD 0).toBitVec := by rw [octet,ga,ptr,val]; exact octet_wide _
  obtain ⟨b,hb,gb⟩ := ha.put l lt byte xf04
  obtain ⟨d,pd,gd⟩ := xf08 hb.toSite.tracked
  obtain ⟨e,pe,ge,fe⟩ := xf0b pd
  obtain ⟨u,pu,gu⟩ := xf0e pe
  have count : gpr d 2 = BitVec.ofNat 64 xs.length := by rw [gd,gb,ga]; exact h.len
  have idx : gpr d 1 = BitVec.ofNat 64 k + 1 := by
    rw [gd,gb,ga]; exact congrArg (· + (1 : Word)) h.idx
  rw [fe,count,idx,copyBranch lt small] at pu
  refine ⟨u,hb.scratch pu ?_,?_,?_,?_,?_⟩
  · intro r _ n _ _ _; rw [gu,ge,gd,setReg,ite_eq_right n]
  · rw [gu,ge,gd,gb,ga]; exact h.dest
  · rw [gu,ge,gd,gb,ga]; exact h.src
  · rw [gu,ge,idx,BitVec.ofNat_add]; rfl
  · rw [gu,ge,count]

theorem memcpy_ret_traced (h : Binary.Site memcpyCode s 0xef0) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) :
    ∃ u, TracedReturned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨a,ha,keep⟩ := libEnter h l.toLibLayout 0xef1 0xef4 (fun p => xef1 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := xef4 ha.toSite.tracked
  obtain ⟨d,pd,gd,fd⟩ := xef7 pb
  obtain ⟨e,pe,ge⟩ := xefa pd
  have count : gpr b 2 = BitVec.ofNat 64 xs.length := by rw [gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, LibAt memcpyCode s u 0xf10 (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := xefc pe
    obtain ⟨g,pg,gg⟩ := xefe pf
    have hg : WriteAt memcpyCode s g xs 0xf00 0 := by
      refine ⟨ha.scratch pg ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gg,gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gg,gf]; exact dst
      · rw [gg,gf,ge,gd,gb]; exact keep 6 (by decide) (by decide)
      · rw [gg,gf,BitVec.xor_self]; rfl
      · rw [gg,gf,ge,gd]; exact count
    exact writeLoop (fun state more => memcpyStep l input small state more) hg pos
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu⟩ := libLeave hz l.finish 0xf11 rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,hu⟩

theorem memcpy_ret (h : Binary.Site memcpyCode s 0xef0) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) :
    ∃ u, Returned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨u,r⟩ := memcpy_ret_traced h l input len small
  exact ⟨u,r.forget⟩

omit [StackModel σ] in
private theorem memsetStep (l : WriteLayout memsetCode s xs) (input : ∀ b ∈ xs, b.toBitVec = octet s 6)
    (small : xs.length < 2^64) (h : WriteAt memsetCode s t xs 0xf30 k) (lt : k < xs.length) :
    ∃ u, WriteAt memsetCode s u xs (if k+1 = xs.length then 0xf3c else 0xf30) (k+1) := by
  have byte : octet t 6 = (xs[k]?.getD 0).toBitVec := by
    rw [octet,h.src,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (input _ (List.getElem_mem lt)).symm
  obtain ⟨b,hb,gb⟩ := h.put l lt byte xf30
  obtain ⟨d,pd,gd⟩ := xf34 hb.toSite.tracked
  obtain ⟨e,pe,ge,fe⟩ := xf37 pd
  obtain ⟨u,pu,gu⟩ := xf3a pe
  have count : gpr d 2 = BitVec.ofNat 64 xs.length := by rw [gd,gb]; exact h.len
  have idx : gpr d 1 = BitVec.ofNat 64 k + 1 := by
    rw [gd,gb]; exact congrArg (· + (1 : Word)) h.idx
  rw [fe,count,idx,copyBranch lt small] at pu
  refine ⟨u,hb.scratch pu ?_,?_,?_,?_,?_⟩
  · intro r _ n _ _ _; rw [gu,ge,gd,setReg,ite_eq_right n]
  · rw [gu,ge,gd,gb]; exact h.dest
  · rw [gu,ge,gd,gb]; exact h.src
  · rw [gu,ge,idx,BitVec.ofNat_add]; rfl
  · rw [gu,ge,count]

theorem memset_ret_traced (h : Binary.Site memsetCode s 0xf20) (l : WriteLayout memsetCode s xs)
    (input : ∀ b ∈ xs, b.toBitVec = octet s 6) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) :
    ∃ u, TracedReturned memsetCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨a,ha,keep⟩ := libEnter h l.toLibLayout 0xf21 0xf24 (fun p => xf21 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := xf24 ha.toSite.tracked
  obtain ⟨d,pd,gd,fd⟩ := xf27 pb
  obtain ⟨e,pe,ge⟩ := xf2a pd
  have count : gpr b 2 = BitVec.ofNat 64 xs.length := by rw [gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, LibAt memsetCode s u 0xf3c (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := xf2c pe
    obtain ⟨g,pg,gg⟩ := xf2e pf
    have hg : WriteAt memsetCode s g xs 0xf30 0 := by
      refine ⟨ha.scratch pg ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gg,gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gg,gf]; exact dst
      · rw [gg,gf,ge,gd,gb]; exact keep 6 (by decide) (by decide)
      · rw [gg,gf,BitVec.xor_self]; rfl
      · rw [gg,gf,ge,gd]; exact count
    exact writeLoop (fun state more => memsetStep l input small state more) hg pos
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu⟩ := libLeave hz l.finish 0xf3d rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,hu⟩

theorem memset_ret (h : Binary.Site memsetCode s 0xf20) (l : WriteLayout memsetCode s xs)
    (input : ∀ b ∈ xs, b.toBitVec = octet s 6) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) :
    ∃ u, Returned memsetCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨u,r⟩ := memset_ret_traced h l input len small
  exact ⟨u,r.forget⟩

def tempPtr : Word := 0x10000c0c0
def workPtr : Word := 0x1000032e8
def workWord : Bytes := [119,111,114,107]
def scratch (s : X86.State σ) : Word := gpr s 5 + (-384#64)
def pathSave (s : X86.State σ) : σ := memStore s.external (gpr s 5 + (-88#64)) (gpr s 0)

structure SubFrame (s a : X86.State σ) (m : σ) (pc : Nat) : Prop where
  sp : stackPtr a = pushAddr s
  bp : gpr a 5 = gpr s 5
  mem : a.external = memStore m (pushAddr s) (pcAt pc)

def InTemp (raw : Bytes) (a : Word) (part : Bytes) : Prop :=
  ∃ pre tail : Bytes, raw = pre ++ part ++ tail ∧ a = bump tempPtr pre.length

inductive PathWrites (s : X86.State σ) (raw : Bytes) : Bytes → σ → Prop where
  | start : PathWrites s raw [] (pathSave s)
  | frame {buf m a pc} : PathWrites s raw buf m → SubFrame s a m pc →
      PathWrites s raw buf (libSpill a)
  | clear {m a} : PathWrites s raw [] m → SubFrame s a m 0x7fd → gpr a 7 = scratch s →
      PathWrites s raw [] (writePrefix a (List.replicate 262 0) 262)
  | word {m} : PathWrites s raw [] m →
      PathWrites s raw [47,119,111,114] (memStore m (scratch s) (0x726f772f#32))
  | letter {m} : PathWrites s raw [47,119,111,114] m →
      PathWrites s raw [47,119,111,114,107] (memStore m (gpr s 5 + (-380#64)) (107#8))
  | save8 {m} : PathWrites s raw [] m →
      PathWrites s raw [] (memStore m (gpr s 5 + (-80#64)) (0#64))
  | save9 {m} : PathWrites s raw [] m →
      PathWrites s raw [] (memStore m (gpr s 5 + (-72#64)) (4#64))
  | slash {m buf} : PathWrites s raw buf m → buf.length < 262 →
      PathWrites s raw (buf ++ [47]) (memStore m (bump (scratch s) buf.length) (47#8))
  | append {m buf a part} : PathWrites s raw buf m → SubFrame s a m 0x906 →
      gpr a 7 = bump (scratch s) buf.length → InTemp raw (gpr a 6) part →
      buf.length + part.length < 262 →
      PathWrites s raw (buf ++ part) (writePrefix a part part.length)
  | truncate {m buf suffix} : PathWrites s raw (buf ++ suffix) m → PathWrites s raw buf m

structure PathView (s t : X86.State σ) (raw buf : Bytes) (root : Bool) : Prop where
  code : CodeIn toolArgsCode.code t
  input : CStringAt t tempPtr raw
  call : DataWritable t (pushAddr s) 8
  read : ByteSource t (scratch s) buf
  first : DataWritable t (scratch s) 4
  letter : DataWritable t (gpr s 5 + (-380#64)) 1
  sep : buf.length < 262 → DataWritable t (bump (scratch s) buf.length) 1
  save8 : DataWritable t (gpr s 5 + (-80#64)) 8
  save9 : DataWritable t (gpr s 5 + (-72#64)) 8
  slot : DataReadable t (gpr s 5 + (-88#64)) 8
  dst : memLoad t.external (gpr s 5 + (-88#64)) 64 = gpr s 0
  tag : DataReadable t (gpr s 5 + (-60#64)) 4
  allow : (memLoad t.external (gpr s 5 + (-60#64)) 32 == 0) = root

structure PathLayout (s : X86.State σ) (raw : Bytes) (root : Bool) : Prop where
  input : CStringAt s tempPtr raw
  size : raw.length < 2^64
  save : DataWritable s (gpr s 5 + (-88#64)) 8
  view : ∀ {t : X86.State σ} {buf}, PathWrites s raw buf t.external → PathView s t raw buf root
  len : ∀ {a : X86.State σ} {m}, PathWrites s raw [] m → SubFrame s a m 0x7de →
    gpr a 7 = tempPtr → CodeIn strlenCode.code a ∧ LibLayout strlenCode a ∧
    ∀ t : X86.State σ, t.external = libSpill a → CStringAt t (gpr a 7) raw
  init : ∀ {a : X86.State σ} {m}, PathWrites s raw [] m → SubFrame s a m 0x7fd →
    gpr a 7 = scratch s → CodeIn memsetCode.code a ∧ WriteLayout memsetCode a (List.replicate 262 0)
  cmp : ∀ {a : X86.State σ} {m part}, PathWrites s raw [] m → SubFrame s a m 0x92c →
    InTemp raw (gpr a 7) part → part.length = 4 → gpr a 6 = workPtr →
    CodeIn memcmpCode.code a ∧ LibLayout memcmpCode a ∧
    ∀ t : X86.State σ, t.external = libSpill a →
      ByteSource t (gpr a 7) part ∧ ByteSource t (gpr a 6) workWord
  slots : ∀ {a : X86.State σ} {m}, PathWrites s raw [] m →
    SubFrame s a (memStore (memStore m (gpr s 5 + (-80#64)) (0#64)) (gpr s 5 + (-72#64)) (4#64)) 0x92c →
    ∀ t : X86.State σ, t.external = libSpill a →
    DataReadable t (gpr s 5 + (-80#64)) 8 ∧ memLoad t.external (gpr s 5 + (-80#64)) 64 = 0 ∧
    DataReadable t (gpr s 5 + (-72#64)) 8 ∧ memLoad t.external (gpr s 5 + (-72#64)) 64 = 4
  copy : ∀ {a : X86.State σ} {m buf part}, PathWrites s raw buf m → SubFrame s a m 0x906 →
    gpr a 7 = bump (scratch s) buf.length → InTemp raw (gpr a 6) part → buf.length + part.length < 262 →
    CodeIn memcpyCode.code a ∧ WriteLayout memcpyCode a part ∧ CopyInput a part
  finish : ∀ {a : X86.State σ} {m buf}, PathWrites s raw buf m → SubFrame s a m 0x97e →
    gpr a 7 = gpr s 0 → gpr a 6 = scratch s → buf.length < 256 →
    CodeIn memcpyCode.code a ∧ WriteLayout memcpyCode a buf ∧ CopyInput a buf ∧
    ∀ t : X86.State σ, t.external = writePrefix a buf buf.length →
      CodeIn toolArgsCode.code t ∧ DataWritable t (bump (gpr s 0) buf.length) 1 ∧
      ∀ u : X86.State σ, u.external = memStore t.external (bump (gpr s 0) buf.length) (0#8) →
        CodeIn toolArgsCode.code u ∧ ByteSource u (gpr s 0) (buf ++ [0])

variable {root : Bool} {buf part : Bytes}

private structure PathAt (s t : X86.State σ) (raw buf : Bytes) (pc : Nat) : Prop
    extends Binary.Site toolArgsCode t pc where
  walk : ParserRoute s t
  writes : PathWrites s raw buf t.external
  sp : gpr t 4 = gpr s 4
  bp : gpr t 5 = gpr s 5
  bx : gpr t 3 = gpr s 3
  hold : gpr t 13 = gpr s 13

omit [StackModel σ] [DataModel σ] in
private theorem PathAt.move (h : PathAt s t raw buf i) (p : Cursor toolArgsCode t u j)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) (bx : gpr u 3 = gpr t 3)
    (hold : gpr u 13 = gpr t 13) :
    PathAt s u raw buf j :=
  ⟨p.toSite,h.walk.join (.ofLocal p.route),by rw [p.mem]; exact h.writes,sp.trans h.sp,bp.trans h.bp,bx.trans h.bx,hold.trans h.hold⟩

omit [StackModel σ] in
private theorem PathAt.store {n : Nat} {a : Word} {b : BitVec n} {next : Bytes} (h : PathAt s t raw buf i)
    (l : PathLayout s raw root) (w : PutBlock t u j a b) (writes : PathWrites s raw next u.external)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) :
    PathAt s u raw next j :=
  ⟨⟨w.ready,w.rip,h.wide,(l.view writes).code⟩,h.walk.join (.one h.rip w.trace low),writes,
    by rw [w.regs,h.sp],by rw [w.regs,h.bp],by rw [w.regs,h.bx],by rw [w.regs,h.hold]⟩

omit [StackModel σ] [DataModel σ] in
private theorem PathAt.invoke {dest retPC : Nat} {a : X86.State σ} (h : PathAt s t raw buf i)
    (push : Pushed t a dest (pcAt retPC)) : SubFrame s a t.external retPC := by
  have sp : pushAddr t = pushAddr s := congrArg (· - (8 : Word)) h.sp
  exact ⟨push.sp.trans sp,(push.keep 5 (by decide)).trans h.bp,by rw [push.mem,sp]⟩

omit [StackModel σ] [DataModel σ] in
private theorem PathAt.resume {dest retPC : Nat} {a : X86.State σ}
    (h : PathAt s t raw buf i) (push : Pushed t a dest (pcAt retPC)) (result : TracedReturned c a u after verdict)
    (code : CodeIn toolArgsCode.code u)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) (early : Early c := by decide) :
    Binary.Site toolArgsCode u retPC ∧ ParserRoute s u ∧ gpr u 4 = gpr s 4 ∧
      ∀ r ∈ preserved, gpr u r = gpr t r := by
  have ip : u.RIP = pcAt retPC := by
    rw [result.rip]; change memLoad a.external (stackPtr a) 64 = _; rw [push.sp,push.slot]
  refine ⟨⟨result.ready,ip,h.wide,code⟩,(h.walk.join (.one h.rip push.trace low)).join (.ofFlow (result.path.resume (by rw [ip]; exact push.resume)) early),?_,?_⟩
  · change stackPtr u = _
    rw [result.sp,push.sp,pushAddr,BitVec.sub_add_cancel]; exact h.sp
  · intro r hr
    have n : ∀ x ∈ preserved, x ≠ 4 := by decide
    rw [result.saved r hr,push.keep r (by simpa using n r hr)]

omit [StackModel σ] in
private theorem PathAt.back {dest retPC : Nat} {a : X86.State σ} {next : Bytes}
    (h : PathAt s t raw buf i) (l : PathLayout s raw root)
    (push : Pushed t a dest (pcAt retPC)) (result : TracedReturned c a u after verdict)
    (writes : PathWrites s raw next u.external)
    (low : (pcAt i).toNat < 0x1000018d9 := by decide) (early : Early c := by decide) :
    PathAt s u raw next retPC ∧ ∀ r ∈ preserved, gpr u r = gpr t r := by
  obtain ⟨site,p,sp,keep⟩ := h.resume push result (l.view writes).code low early
  exact ⟨⟨site,p,writes,sp,(keep 5 (by decide)).trans h.bp,(keep 3 (by decide)).trans h.bx,(keep 13 (by decide)).trans h.hold⟩,keep⟩

def PathOutput (s : X86.State σ) (raw buf : Bytes) (m : σ) : Prop :=
  ∃ before a, PathWrites s raw buf before ∧ SubFrame s a before 0x97e ∧
    gpr a 7 = gpr s 0 ∧ gpr a 6 = scratch s ∧ gpr a 2 = BitVec.ofNat 64 buf.length ∧
    m = memStore (writePrefix a buf buf.length) (bump (gpr s 0) buf.length) (0#8)

structure PathExit (s t : X86.State σ) (raw : Bytes) (result : Option Bytes) : Prop where
  route : ParserRoute s t
  site : Binary.Site toolArgsCode t (if result.isSome then 0x769 else 0x77e)
  sp : gpr t 4 = gpr s 4
  bp : gpr t 5 = gpr s 5
  bx : gpr t 3 = gpr s 3
  hold : gpr t 13 = gpr s 13
  flag : gpr t 12 = if result.isSome then 1 else 0
  memory : match result with
    | none => t.external = s.external ∨ ∃ buf, PathWrites s raw buf t.external
    | some dest => ByteSource t (gpr s 0) dest ∧ ∃ buf, dest = buf ++ [0] ∧ PathOutput s raw buf t.external

omit [StackModel σ] in
theorem PathExit.walk {result : Option Bytes} (h : PathExit s t raw result) : Walk s t :=
  h.route.path

private def PathDone (s : X86.State σ) (raw : Bytes) (result : Option Bytes) :=
  ∃ t, PathExit s t raw result

private theorem pathFailure (p : Binary.Site toolArgsCode t 0x992) (w : ParserRoute s t)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) (bx : gpr t 3 = gpr s 3)
    (hold : gpr t 13 = gpr s 13)
    (mem : t.external = s.external ∨ ∃ buf, PathWrites s raw buf t.external) : PathDone s raw none := by
  obtain ⟨a,pa,ga⟩ := clearPathFlag_traced p.tracked
  obtain ⟨b,pb,gb⟩ := jumpFieldTail_traced pa
  refine ⟨b,w.join (.ofLocal pb.route),pb.toSite,?_,?_,?_,?_,?_,?_⟩
  · rw [gb,ga]; exact sp
  · rw [gb,ga]; exact bp
  · rw [gb,ga]; exact bx
  · rw [gb,ga]; exact hold
  · rw [gb,ga,BitVec.xor_self]; rfl
  · rw [pb.mem]; exact mem

private theorem pathBad (p : Binary.Site toolArgsCode t 0x989) (w : ParserRoute s t)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) (bx : gpr t 3 = gpr s 3)
    (hold : gpr t 13 = gpr s 13)
    (zero : dword t 12 = 0)
    (mem : t.external = s.external ∨ ∃ buf, PathWrites s raw buf t.external) : PathDone s raw none := by
  obtain ⟨a,pa,ga,fa⟩ := x989 p.tracked
  obtain ⟨b,pb,gb⟩ := x98c pa
  rw [fa,zero] at pb
  exact pathFailure pb.toSite (w.join (.ofLocal pb.route)) (by rw [gb,ga,sp]) (by rw [gb,ga,bp])
    (by rw [gb,ga,bx]) (by rw [gb,ga,hold]) (by rw [pb.mem]; exact mem)

private theorem PathAt.bad (h : PathAt s t raw buf 0x989) (zero : dword t 12 = 0) :
    PathDone s raw none :=
  pathBad h.toSite h.walk h.sp h.bp h.bx h.hold zero (.inr ⟨_,h.writes⟩)

private theorem rejectPart (h : PathAt s t raw buf 0x8ce) (stop : octet t 2 = 1) :
    PathDone s raw none := by
  obtain ⟨a,pa,ga⟩ := x8ce h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x8d1 pa
  obtain ⟨d,pd,gd⟩ := x8d4 pb
  rw [fb,show octet a 2 = 1 by rw [octet,ga]; exact stop] at pd
  obtain ⟨e,pe,ge⟩ := x8da pd
  obtain ⟨f,pf,gf⟩ := x99a pe
  obtain ⟨g,pg,gg,fg⟩ := x99d pf
  obtain ⟨z,pz,gz⟩ := x9a0 pg
  rw [fg,show dword f 12 = 0 by rw [dword,gf,BitVec.xor_self]; rfl] at pz
  obtain ⟨u,pu,gu⟩ := x9a6 pz
  have hu : PathAt s u raw buf 0x992 := by
    apply h.move pu
    all_goals rw [gu,gz,gg,gf,ge,gd,gb,ga]; rfl
  exact pathFailure hu.toSite hu.walk hu.sp hu.bp hu.bx hu.hold (.inr ⟨_,hu.writes⟩)

private theorem finishCopy (l : PathLayout s raw root) (h : PathAt s t raw buf 0x965)
    (used : gpr t 8 = BitVec.ofNat 64 buf.length) (size : buf.length < 256) :
    PathDone s raw (some (buf ++ [0])) := by
  have view := l.view h.writes
  obtain ⟨a,pa,ga⟩ := x965 h.toSite.tracked (by rw [h.bp]; exact view.slot)
  obtain ⟨b,pb,gb⟩ := x969 pa
  obtain ⟨d,pd,gd⟩ := x96c pb
  obtain ⟨e,pe,ge⟩ := x973 pd
  obtain ⟨f,pf,gf⟩ := x976 pe
  have hf : PathAt s f raw buf 0x979 := by
    apply h.move pf
    all_goals rw [gf,ge,gd,gb,ga]; rfl
  have stack : pushAddr f = pushAddr s := congrArg (· - (8 : Word)) hf.sp
  obtain ⟨g,push⟩ := ToolsTrace.direct hf.toSite (by rw [stack]; exact (l.view hf.writes).call)
    0xef0 0x97e 0x572 rfl rfl rfl rfl (by decide)
  have frame := hf.invoke push
  have dst : gpr f 14 = gpr s 0 := by rw [gf,ge,gd,gb,ga,h.bp,view.dst]; rfl
  have val : gpr g 7 = gpr s 0 := by rw [push.keep 7 (by decide),gf,ge,gd,gb,ga,h.bp,view.dst]; rfl
  have src : gpr g 6 = scratch s := by rw [push.keep 6 (by decide),gf,ge,gd,gb,ga]; exact congrArg (· + (-384#64)) h.bp
  have cnt : gpr g 2 = BitVec.ofNat 64 buf.length := by rw [push.keep 2 (by decide),gf,ge,gd,gb,ga]; exact used
  obtain ⟨code,layout,input,last⟩ := l.finish hf.writes frame val src size
  obtain ⟨y,ret⟩ := memcpy_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ layout input cnt (by omega)
  obtain ⟨cy,wr,output⟩ := last y ret.mem
  obtain ⟨site,walk,sp,keep⟩ := hf.resume push ret cy
  have addr : gpr y 14 + (gpr y 15 <<< 0) + 0 = bump (gpr s 0) buf.length := by
    rw [keep 14 (by decide),keep 15 (by decide),dst,BitVec.shiftLeft_zero,
      show gpr f 15 = BitVec.ofNat 64 buf.length by rw [gf,ge,gd,gb,ga]; exact used]
    exact BitVec.add_zero _
  obtain ⟨z,w⟩ := x97e site (by rw [addr]; exact wr)
  have mem := w.mem
  rw [addr] at mem
  obtain ⟨cz,bytes⟩ := output z mem
  have hz : Binary.Site toolArgsCode z 0x983 := ⟨w.ready,w.rip,h.wide,cz⟩
  obtain ⟨r,pr,gr⟩ := x983 hz.tracked
  obtain ⟨m,pm,gm,fm⟩ := x989 pr
  obtain ⟨u,pu,gu⟩ := x98c pm
  rw [fm,show dword r 12 = 1 by rw [dword,gr]; rfl] at pu
  refine ⟨u,((walk.join (.one site.rip w.trace)).join (.ofLocal pu.route)),pu.toSite,?_,?_,?_,?_,?_,
    sameBytes bytes pu.mem,buf,rfl,f.external,g,hf.writes,frame,val,src,cnt,?_⟩
  · rw [gu,gm,gr,w.regs]; exact sp
  · rw [gu,gm,gr,w.regs]; exact (keep 5 (by decide)).trans hf.bp
  · rw [gu,gm,gr,w.regs]; exact (keep 3 (by decide)).trans hf.bx
  · rw [gu,gm,gr,w.regs]; exact (keep 13 (by decide)).trans hf.hold
  · rw [gu,gm,gr]; rfl
  · rw [pu.mem,mem,ret.mem]

private def finishBuffer (root : Bool) (buf : Bytes) : Option Bytes :=
  if buf.isEmpty || (buf.length == 5 && !root) || buf.length ≥ 256 then none
  else some (buf ++ [0])

omit [Bindings] in
private theorem smallCount (i j : Nat) (hi : i < 2^64) (hj : j < 2^64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 j) = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  constructor
  · intro h
    have q := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at q
    exact q
  · intro eq; rw [eq]

omit [Bindings] in
private theorem checkRoot (x y : Bool) :
    (!((((if !x then 1 else 0) : BitVec 8) &&& (if y then 1 else 0)) == 0)) = (y && !x) := by
  cases x <;> cases y <;> decide

private theorem finishPath (l : PathLayout s raw root) (h : PathAt s t raw buf 0x942)
    (used : gpr t 8 = BitVec.ofNat 64 buf.length) (size : buf.length < 262) :
    PathDone s raw (finishBuffer root buf) := by
  obtain ⟨a,pa,ga⟩ := x942 h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x945 pa
  obtain ⟨d,pd,gd⟩ := x948 pb
  rw [fb,show gpr a 8 = BitVec.ofNat 64 buf.length by rw [ga]; exact used] at pd
  by_cases empty : buf = []
  · subst buf
    have hd : PathAt s d raw [] 0x989 := by
      apply h.move pd
      all_goals rw [gd,gb,ga]; rfl
    exact hd.bad (by rw [dword,gd,gb,ga,BitVec.xor_self]; rfl)
  rw [countNonzero (List.length_pos_iff.mpr empty) (by omega)] at pd
  have hd : PathAt s d raw buf 0x94a := by
    apply h.move pd
    all_goals rw [gd,gb,ga]; rfl
  have zero : gpr d 12 = 0 := by rw [gd,gb,ga,BitVec.xor_self]; rfl
  have n : gpr d 8 = BitVec.ofNat 64 buf.length := by rw [gd,gb,ga]; exact used
  obtain ⟨e,pe,ge,fe⟩ := x94a hd.toSite.tracked (by rw [hd.bp]; exact (l.view hd.writes).tag)
  obtain ⟨f,pf,gf⟩ := x94e pe
  obtain ⟨g,pg,gg,fg⟩ := x951 pf
  obtain ⟨r,pr,gr⟩ := x955 pg
  obtain ⟨m,pm,gm,fm⟩ := x958 pr
  obtain ⟨z,pz,gz⟩ := x95f pm
  have nr : gpr r 8 = BitVec.ofNat 64 buf.length := by rw [gr,gg,gf,ge]; exact n
  rw [fm,nr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at pz
  simp only [finishBuffer,List.isEmpty_eq_false_iff.mpr empty,Bool.false_or]
  by_cases fit : buf.length ≤ 255
  · rw [decide_eq_true fit] at pz
    obtain ⟨p,pp,gp,fp⟩ := x961 pz
    obtain ⟨u,pu,gu⟩ := x963 pp
    rw [fe,hd.bp,(l.view hd.writes).allow] at gf
    rw [show gpr f 8 = BitVec.ofNat 64 buf.length by rw [gf,ge]; exact n,
      show (5 : Word) = BitVec.ofNat 64 5 by rfl, smallCount buf.length 5 (by omega) (by decide)] at fg
    have al : octet z 0 = if !root then 1 else 0 := by
      rw [octet,gz,gm,gr,gg,gf]
      exact setWidth_mergeGPR8 _ _
    have cl : octet z 1 = if buf.length == 5 then 1 else 0 := by
      rw [octet,gz,gm,gr,fg]
      exact setWidth_mergeGPR8 _ _
    rw [fp,al,cl,checkRoot] at pu
    rw [decide_eq_false (show ¬buf.length ≥ 256 by omega),Bool.or_false]
    cases bad : (buf.length == 5 && !root) <;> rw [bad] at pu
    · apply finishCopy l (t := u) _ _ (by omega)
      · apply hd.move pu
        all_goals rw [gu,gp,gz,gm,gr,gg,gf,ge]; rfl
      · rw [gu,gp,gz,gm]; exact nr
    · have hu : PathAt s u raw buf 0x989 := by
        apply hd.move pu
        all_goals rw [gu,gp,gz,gm,gr,gg,gf,ge]; rfl
      exact hu.bad (by rw [dword,gu,gp,gz,gm,gr,gg,gf,ge]; exact congrArg (BitVec.setWidth 32) zero)
  · rw [decide_eq_false fit] at pz
    rw [decide_eq_true (show buf.length ≥ 256 by omega),Bool.or_true]
    have hz : PathAt s z raw buf 0x989 := by
      apply hd.move pz
      all_goals rw [gz,gm,gr,gg,gf,ge]; rfl
    exact hz.bad (by rw [dword,gz,gm,gr,gg,gf,ge]; exact congrArg (BitVec.setWidth 32) zero)

variable {stop : Word}

private def PartExit (s : X86.State σ) (raw : Bytes) (stop : Word) : Option Bytes → Prop
  | none => PathDone s raw none
  | some buf => ∃ t, PathAt s t raw buf 0x825 ∧ gpr t 8 = BitVec.ofNat 64 buf.length ∧ gpr t 15 = stop

omit [StackModel σ] in
private theorem continuePart (h : PathAt s t raw buf 0x8ce) (even : octet t 2 &&& 1 = 0)
    (used : gpr t 12 = BitVec.ofNat 64 buf.length) (pos : gpr t 15 = stop) :
    PartExit s raw stop (some buf) := by
  obtain ⟨a,pa,ga⟩ := x8ce h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x8d1 pa
  obtain ⟨u,pu,gu⟩ := x8d4 pb
  rw [fb,show octet a 2 = octet t 2 by rw [octet,ga]; rfl,even] at pu
  refine ⟨u,h.move pu ?_ ?_ ?_ ?_,?_,?_⟩
  · rw [gu,gb,ga]; rfl
  · rw [gu,gb,ga]; rfl
  · rw [gu,gb,ga]; rfl
  · rw [gu,gb,ga]; rfl
  · rw [gu,gb,ga]; exact used
  · rw [gu,gb,ga]; exact pos

private theorem badComponent (h : PathAt s t raw buf 0x8cb) (one : octet t 2 = 1) :
    PathDone s raw none := by
  obtain ⟨a,pa,ga⟩ := x8cb h.toSite.tracked
  apply rejectPart (h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl))
  rw [octet,ga]; exact one

private theorem badAbsolute (h : PathAt s t raw buf 0x93d) (one : octet t 2 = 1) :
    PathDone s raw none := by
  obtain ⟨a,pa,ga⟩ := x93d h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x940 pa
  apply rejectPart (h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl))
  rw [octet,gb,ga]; exact one

private structure CopyRegs (t : X86.State σ) (raw buf part : Bytes) (stop : Word) : Prop where
  used : gpr t 8 = BitVec.ofNat 64 buf.length
  count : gpr t 9 = BitVec.ofNat 64 part.length
  next : gpr t 12 = BitVec.ofNat 64 (buf ++ 47 :: part).length
  src : InTemp raw (gpr t 14) part
  pos : gpr t 15 = stop

private theorem copyPart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x8e4)
    (r : CopyRegs t raw buf part stop) (fit : buf.length + 1 + part.length < 262) :
    PartExit s raw stop (some (buf ++ 47 :: part)) := by
  have ptr : gpr t 5 + (gpr t 8 <<< 0) + (-384#64) = bump (scratch s) buf.length := by
    rw [h.bp,r.used,BitVec.shiftLeft_zero,bump,scratch,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat ..),
      ← BitVec.add_assoc]
  obtain ⟨a,wa⟩ := x8e4 h.toSite (by rw [ptr]; exact (l.view h.writes).sep (by omega))
  have ha := h.store l wa (next := buf ++ [47]) (by rw [wa.mem,ptr]; exact h.writes.slash (by omega))
  obtain ⟨b,pb,gb⟩ := x8ed ha.toSite.tracked
  obtain ⟨d,pd,gd⟩ := x8f0 pb
  obtain ⟨e,pe,ge⟩ := x8f4 pd
  obtain ⟨f,pf,gf⟩ := x8fb pe
  obtain ⟨g,pg,gg⟩ := x8fe pf
  have hg : PathAt s g raw (buf ++ [47]) 0x901 := by
    apply ha.move pg
    all_goals rw [gg,gf,ge,gd,gb]; rfl
  have stack : pushAddr g = pushAddr s := congrArg (· - (8 : Word)) hg.sp
  obtain ⟨m,push⟩ := ToolsTrace.direct hg.toSite (by rw [stack]; exact (l.view hg.writes).call)
    0xef0 0x906 0x5ea rfl rfl rfl rfl (by decide)
  have frame := hg.invoke push
  have dst : gpr m 7 = bump (scratch s) (buf ++ [47]).length := by
    rw [push.keep 7 (by decide),gg,gf,ge,gd,gb,wa.regs,r.used,BitVec.shiftLeft_zero]
    change BitVec.ofNat 64 buf.length + 1 + gpr t 5 + (0#64) + (-384#64) = _
    rw [BitVec.add_zero]
    rw [h.bp,BitVec.add_assoc (_ + 1),BitVec.add_comm (_ + 1),bump,scratch,List.length_append,
      BitVec.ofNat_add]; rfl
  have src : InTemp raw (gpr m 6) part := by
    rw [push.keep 6 (by decide),gg,gf,ge,gd,gb,wa.regs]; exact r.src
  have cnt : gpr m 2 = BitVec.ofNat 64 part.length := by
    rw [push.keep 2 (by decide),gg,gf,ge,gd,gb,wa.regs]; exact r.count
  have size : (buf ++ [47]).length + part.length < 262 := by simpa using fit
  obtain ⟨code,layout,input⟩ := l.copy hg.writes frame dst src size
  obtain ⟨y,ret⟩ := memcpy_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ layout input cnt (by omega)
  have writes : PathWrites s raw (buf ++ 47 :: part) y.external := by
    rw [ret.mem,show buf ++ 47 :: part = (buf ++ [47]) ++ part by simp]
    exact hg.writes.append frame dst src size
  obtain ⟨hy,keep⟩ := hg.back l push ret writes
  obtain ⟨z,pz,gz⟩ := x906 hy.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x908 pz
  have hu : PathAt s u raw (buf ++ 47 :: part) 0x8ce := by
    apply hy.move pu
    all_goals rw [gu,gz]; rfl
  apply continuePart hu
  · rw [octet,gu,gz,BitVec.xor_self]; change (0#8) &&& 1 = 0; decide
  · rw [gu,gz]; change gpr y 12 = _
    rw [keep 12 (by decide),gg,gf,ge,gd,gb,wa.regs]; exact r.next
  · rw [gu,gz]; change gpr y 15 = _
    rw [keep 15 (by decide),gg,gf,ge,gd,gb,wa.regs]; exact r.pos

private theorem matchWork (l : PathLayout s raw root) (h : PathAt s t raw [] 0x910)
    (r : CopyRegs t raw [] part stop) (four : part.length = 4) :
    PartExit s raw stop (if part ≠ workWord then none else some (47 :: part)) := by
  obtain ⟨b,pb,gb⟩ := x910 h.toSite.tracked
  obtain ⟨d,pd,gd⟩ := x915 pb
  obtain ⟨e,pe,ge⟩ := x918 pd
  have he : PathAt s e raw [] 0x91f := by
    apply h.move pe
    all_goals rw [ge,gd,gb]; rfl
  obtain ⟨f,wf⟩ := x91f he.toSite (by rw [he.bp]; exact (l.view he.writes).save8)
  have m8 : f.external = memStore e.external (gpr s 5 + (-80#64)) (0#64) := by
    rw [wf.mem,he.bp,show gpr e 8 = (0#64) by rw [ge,gd,gb]; exact r.used]
  have hf := he.store l wf (next := []) (by rw [m8]; exact he.writes.save8)
  obtain ⟨g,wg⟩ := x923 hf.toSite (by rw [hf.bp]; exact (l.view hf.writes).save9)
  have m9 : g.external = memStore f.external (gpr s 5 + (-72#64)) (4#64) := by
    rw [wg.mem,hf.bp,show gpr f 9 = (4#64) by rw [wf.regs,ge,gd,gb]; exact r.count.trans (by rw [four])]
  have hg := hf.store l wg (next := []) (by rw [m9]; exact hf.writes.save9)
  have stack : pushAddr g = pushAddr s := congrArg (· - (8 : Word)) hg.sp
  obtain ⟨m,push⟩ := ToolsTrace.direct hg.toSite (by rw [stack]; exact (l.view hg.writes).call)
    0xf40 0x92c 0x614 rfl rfl rfl rfl (by decide)
  have frame := hg.invoke push
  have arg : InTemp raw (gpr m 7) part := by
    rw [push.keep 7 (by decide),wg.regs,wf.regs,ge,gd,gb]; exact r.src
  have src : gpr m 6 = workPtr := by
    rw [push.keep 6 (by decide),wg.regs,wf.regs,ge]; rfl
  have cnt : gpr m 2 = BitVec.ofNat 64 part.length := by
    rw [push.keep 2 (by decide),wg.regs,wf.regs,ge,gd,gb,four]; rfl
  obtain ⟨code,layout,input⟩ := l.cmp hg.writes frame arg four src
  obtain ⟨y,v,ret,test⟩ := memcmp_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ layout input cnt (by omega) four
  have writes : PathWrites s raw [] y.external := by rw [ret.mem]; exact hg.writes.frame frame
  obtain ⟨hy,keep⟩ := hg.back l push ret writes
  rw [m9,m8] at frame
  obtain ⟨_,val8,rd9,val9⟩ := l.slots he.writes frame y ret.mem
  obtain ⟨z,pz,gz⟩ := x92c hy.toSite.tracked (by rw [hy.bp]; exact rd9)
  obtain ⟨p,pp,gp⟩ := x930 pz
  have hp : PathAt s p raw [] 0x935 := by
    apply hy.move pp
    all_goals rw [gp,gz]; rfl
  obtain ⟨q,pq,gq⟩ := x935 pp (by rw [hp.bp]; exact (l.slots he.writes frame p (pp.mem.trans ret.mem)).1)
  obtain ⟨a,pa,ga,fa⟩ := x939 pq
  obtain ⟨u,pu,gu⟩ := x93b pa
  have val : dword q 0 = v := by
    rw [dword,gq,gp,gz]
    change (gpr y 0).setWidth 32 = _
    rw [ret.value,narrow32]
  rw [fa,val] at pu
  by_cases hit : part = workWord
  · rw [test.mpr hit] at pu
    rw [ite_eq_right (by simp [hit])]
    have hu : PathAt s u raw [] 0x8e4 := by
      apply hy.move pu
      all_goals rw [gu,ga,gq,gp,gz]; rfl
    apply copyPart l hu _ (by simp [four])
    constructor
    · rw [gu,ga,gq,hp.bp,pp.mem,val8]; rfl
    · rw [gu,ga,gq,gp,gz,hy.bp,val9,four]; rfl
    · rw [gu,ga,gq,gp,gz]; change gpr y 12 = _
      rw [keep 12 (by decide),wg.regs,wf.regs,ge,gd,gb]; exact r.next
    · rw [gu,ga,gq,gp,gz]; change InTemp raw (gpr y 14) part
      rw [keep 14 (by decide),wg.regs,wf.regs,ge,gd,gb]; exact r.src
    · rw [gu,ga,gq,gp,gz]; change gpr y 15 = _
      rw [keep 15 (by decide),wg.regs,wf.regs,ge,gd,gb]; exact r.pos
  · rw [show (v == 0) = false from beq_eq_false_iff_ne.mpr (fun eq => hit (test.mp eq))] at pu
    rw [ite_eq_left (by exact hit)]
    have hu : PathAt s u raw [] 0x93d := by
      apply hy.move pu
      all_goals rw [gu,ga,gq,gp,gz]; rfl
    exact badAbsolute hu (by rw [octet,gu,ga,gq,gp]; rfl)

private theorem acceptComponent (l : PathLayout s raw root) (h : PathAt s t raw buf 0x8df)
    (r : CopyRegs t raw buf part stop) (fit : buf.length + 1 + part.length < 262)
    (neg : gpr t 0 = -BitVec.ofNat 64 part.length) (one : octet t 2 = 1) :
    PartExit s raw stop (if buf = [] ∧ part ≠ workWord then none else some (buf ++ 47 :: part)) := by
  obtain ⟨a,pa,ga,fa⟩ := x8df h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x8e2 pa
  rw [fa,r.used] at pb
  by_cases empty : buf = []
  · subst buf
    obtain ⟨d,pd,gd,fd⟩ := x90a pb
    obtain ⟨u,pu,gu⟩ := x90e pd
    rw [fd,gb,ga,neg] at pu
    simp only [true_and,List.nil_append]
    by_cases four : part.length = 4
    · rw [four] at pu
      have hu : PathAt s u raw [] 0x910 := by
        apply h.move pu
        all_goals rw [gu,gd,gb,ga]
      apply matchWork l hu _ four
      constructor
      · rw [gu,gd,gb,ga,r.used]
      · rw [gu,gd,gb,ga,r.count]
      · rw [gu,gd,gb,ga,r.next]
      · rw [gu,gd,gb,ga]; exact r.src
      · rw [gu,gd,gb,ga,r.pos]
    · have no : (-BitVec.ofNat 64 part.length == (-4#64)) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro eq
        have q := congrArg (fun x : Word => -x) eq
        rw [BitVec.neg_neg,BitVec.neg_neg] at q
        have nat := congrArg BitVec.toNat q
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at nat
        exact four nat
      rw [no] at pu
      rw [ite_eq_left (show part ≠ workWord from fun e => four (by rw [e]; rfl))]
      have hu : PathAt s u raw [] 0x93d := by
        apply h.move pu
        all_goals rw [gu,gd,gb,ga]
      exact badAbsolute hu (by rw [octet,gu,gd,gb,ga]; exact one)
  · rw [countNonzero (List.length_pos_iff.mpr empty) (by omega)] at pb
    rw [ite_eq_right (fun e => empty e.1)]
    have hb : PathAt s b raw buf 0x8e4 := by
      apply h.move pb
      all_goals rw [gb,ga]
    apply copyPart l hb _ fit
    constructor
    · rw [gb,ga,r.used]
    · rw [gb,ga,r.count]
    · rw [gb,ga,r.next]
    · rw [gb,ga]; exact r.src
    · rw [gb,ga,r.pos]

private structure PartRegs (t : X86.State σ) (raw buf part : Bytes) (stop : Word) : Prop where
  used : gpr t 8 = BitVec.ofNat 64 buf.length
  neg : gpr t 0 = -BitVec.ofNat 64 part.length
  src : InTemp raw (gpr t 14) part
  pos : gpr t 15 = stop

private theorem ordinaryPart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x8ae)
    (r : PartRegs t raw buf part stop) (count : gpr t 9 = BitVec.ofNat 64 part.length)
    (size : buf.length < 262) (neq : part ≠ []) (dot : part ≠ [46]) (parent : part ≠ [46,46]) :
    PartExit s raw stop (appendPart buf part) := by
  rw [appendPart,ite_eq_right (not_or.mpr ⟨neq,dot⟩),ite_eq_right parent]
  obtain ⟨a,pa,ga⟩ := x8ae h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x8b3 pa
  obtain ⟨d,pd,gd⟩ := x8b7 pb
  have small : part.length < 2^64 := by
    obtain ⟨pre,tail,eq,_⟩ := r.src
    have n := l.size
    rw [eq,List.length_append,List.length_append] at n
    omega
  rw [fb,show gpr a 9 = BitVec.ofNat 64 part.length by rw [ga]; exact count,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at pd
  by_cases len : part.length ≤ 60
  · rw [decide_eq_true len] at pd
    obtain ⟨e,pe,ge⟩ := x8b9 pd
    obtain ⟨f,pf,gf⟩ := x8bc pe
    obtain ⟨g,pg,gg⟩ := x8bf pf
    obtain ⟨m,pm,gm,fm⟩ := x8c2 pg
    obtain ⟨u,pu,gu⟩ := x8c9 pm
    have next : gpr g 12 = BitVec.ofNat 64 (buf.length + 1 + part.length) := by
      rw [gg,gf,ge,gd,gb,ga]
      change gpr t 8 - gpr t 0 + 1 = _
      rw [r.used,r.neg,BitVec.sub_eq_add_neg,BitVec.neg_neg,
        show buf.length + 1 + part.length = buf.length + part.length + 1 by omega,
        BitVec.ofNat_add,BitVec.ofNat_add]; rfl
    rw [fm,next,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at pu
    by_cases fit : buf.length + 1 + part.length ≤ 261
    · rw [decide_eq_true fit] at pu
      rw [ite_eq_right (by omega)]
      have hu : PathAt s u raw buf 0x8df := by
        apply h.move pu
        all_goals rw [gu,gm,gg,gf,ge,gd,gb,ga]; rfl
      refine acceptComponent l hu ?_ (by omega) ?_ ?_
      · constructor
        · rw [gu,gm,gg,gf,ge,gd,gb,ga]; exact r.used
        · rw [gu,gm,gg,gf,ge,gd,gb,ga]; exact count
        · rw [gu,gm,next,List.length_append,List.length_cons,show buf.length + 1 + part.length =
              buf.length + (part.length+1) by omega]
        · rw [gu,gm,gg,gf,ge,gd,gb,ga]; exact r.src
        · rw [gu,gm,gg,gf,ge,gd,gb,ga]; exact r.pos
      · rw [gu,gm,gg,gf,ge,gd,gb,ga]; exact r.neg
      · rw [octet,gu,gm,gg,gf,ge,gd,gb,ga]; rfl
    · rw [decide_eq_false fit] at pu
      rw [ite_eq_left (by omega)]
      have hu : PathAt s u raw buf 0x8cb := by
        apply h.move pu
        all_goals rw [gu,gm,gg,gf,ge,gd,gb,ga]; rfl
      exact badComponent hu (by rw [octet,gu,gm,gg,gf,ge,gd,gb,ga]; rfl)
  · rw [decide_eq_false len] at pd
    rw [ite_eq_left (by omega)]
    have hd : PathAt s d raw buf 0x8cb := by
      apply h.move pd
      all_goals rw [gd,gb,ga]; rfl
    exact badComponent hd (by rw [octet,gd,gb,ga]; rfl)

private def PrefixOK (buf : Bytes) : Prop :=
  buf = [] ∨ ∃ xs, buf = 47 :: xs

omit [Bindings] in
private theorem lastBreak (buf : Bytes) (sep : (47 : UInt8) ∈ buf) :
    ∃ pre part : Bytes, buf = pre ++ 47 :: part ∧ 47 ∉ part := by
  induction buf with
  | nil => contradiction
  | cons x xs ih =>
    by_cases has : 47 ∈ xs
    · obtain ⟨pre,part,eq,no⟩ := ih has
      exact ⟨x :: pre,part,by rw [eq]; rfl,no⟩
    · rw [List.mem_cons] at sep
      exact ⟨[],xs,by rw [sep.resolve_right has]; rfl,has⟩

omit [Bindings] in
private theorem prefixSplit (ok : PrefixOK buf) (pos : 5 < buf.length) :
    ∃ pre part : Bytes, buf = pre ++ 47 :: part ∧ 47 ∉ part ∧ PrefixOK pre := by
  obtain ⟨xs,rfl⟩ := ok.resolve_left (by intro eq; rw [eq] at pos; contradiction)
  by_cases has : 47 ∈ xs
  · obtain ⟨pre,part,eq,no⟩ := lastBreak xs has
    exact ⟨47 :: pre,part,by rw [eq]; rfl,no,.inr ⟨pre,rfl⟩⟩
  · exact ⟨[],xs,rfl,has,.inl rfl⟩

omit [Bindings] in
private theorem prefixNext {next : Bytes} (ok : PrefixOK buf) (size : buf.length < 262)
    (result : appendPart buf part = some next) : PrefixOK next ∧ next.length < 262 := by
  unfold appendPart at result
  split at result
  · cases result; exact ⟨ok,size⟩
  split at result
  · split at result
    · contradiction
    · rename_i more
      obtain ⟨pre,tail,eq,no,valid⟩ := prefixSplit ok (by omega)
      rw [eq,trimParent_eq _ no] at result
      cases result
      rw [eq,List.length_append] at size
      exact ⟨valid,by omega⟩
  split at result
  · contradiction
  · rename_i fit
    split at result
    · contradiction
    · cases result
      refine ⟨?_,by rw [List.length_append,List.length_cons]; omega⟩
      rcases ok with rfl | ⟨xs,rfl⟩
      · exact .inr ⟨part,rfl⟩
      · exact .inr ⟨xs ++ 47 :: part,rfl⟩

omit [StackModel σ] in
private theorem popOne (l : PathLayout s raw root) (h : PathAt s t raw (buf ++ [x]) 0x895)
    (used : gpr t 8 = BitVec.ofNat 64 (buf ++ [x]).length) (pos : gpr t 15 = stop) :
    ∃ u, PathAt s u raw buf (if x = 47 then 0x8a4 else 0x895) ∧
      gpr u 8 = BitVec.ofNat 64 buf.length ∧ gpr u 15 = stop := by
  have ptr : gpr t 5 + (gpr t 8 <<< 0) + (-385#64) = bump (scratch s) buf.length := by
    rw [h.bp,used,BitVec.shiftLeft_zero,List.length_append,BitVec.ofNat_add]
    change gpr s 5 + (BitVec.ofNat 64 buf.length + 1) + (-385#64) = _
    rw [BitVec.add_assoc,BitVec.add_assoc,show (1 : Word) + (-385#64) = -384#64 by decide,
      BitVec.add_comm (BitVec.ofNat ..),← BitVec.add_assoc]; rfl
  have bytes := ((l.view h.writes).read.cut (d := buf) (raw := [x]))
  have val := resident8 bytes.data 0 (by simp)
  rw [bump,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at val
  have rd := bytes.read 0 (by simp)
  rw [bump,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at rd
  obtain ⟨a,pa,ga,fa⟩ := x895 h.toSite.tracked (by rw [ptr]; exact rd)
  obtain ⟨b,pb,gb,fb⟩ := x89e pa
  obtain ⟨u,pu,gu⟩ := x8a2 pb
  rw [fb,fa,ptr,val] at pu
  change Cursor _ _ _ (if !(x.toBitVec == (47 : UInt8).toBitVec) then 0x895 else 0x8a4) at pu
  rw [octetEq,show (if !decide (x = 47) then 0x895 else 0x8a4) = (if x = 47 then 0x8a4 else 0x895)
    by by_cases eq : x = 47 <;> simp [eq]] at pu
  have hu : PathAt s u raw (buf ++ [x]) (if x = 47 then 0x8a4 else 0x895) := by
    apply h.move pu
    all_goals rw [gu,gb,ga]; rfl
  refine ⟨u,⟨hu.toSite,hu.walk,.truncate hu.writes,hu.sp,hu.bp,hu.bx,hu.hold⟩,?_,?_⟩
  · rw [gu,gb,ga,used,List.length_append,BitVec.ofNat_add]
    change BitVec.ofNat 64 buf.length + 1 + (-1#64) = _
    rw [BitVec.add_assoc,show (1 : Word) + (-1#64) = 0#64 by decide,BitVec.add_zero]
  · rw [gu,gb,ga]; exact pos

private theorem popLoop (l : PathLayout s raw root) (no : 47 ∉ part)
    (h : PathAt s t raw (buf ++ 47 :: part.reverse) 0x895)
    (used : gpr t 8 = BitVec.ofNat 64 (buf ++ 47 :: part.reverse).length)
    (pos : gpr t 15 = stop) : PartExit s raw stop (some buf) := by
  induction part generalizing t with
  | nil =>
    obtain ⟨a,ha,n,ptr⟩ := popOne l (buf := buf) (x := 47) h used pos
    obtain ⟨b,pb,gb⟩ := x8a4 ha.toSite.tracked
    obtain ⟨d,pd,gd⟩ := x8a9 pb
    obtain ⟨u,pu,gu⟩ := x8ac pd
    have hu : PathAt s u raw buf 0x8ce := by
      apply ha.move pu
      all_goals rw [gu,gd,gb]; rfl
    apply continuePart hu
    · rw [octet,gu,gd,gb]; change (2#8) &&& 1 = 0; decide
    · rw [gu,gd,gb]; exact n
    · rw [gu,gd,gb]; exact ptr
  | cons x xs ih =>
    have neq : x ≠ 47 := by intro eq; subst x; exact no (by simp)
    have eq : buf ++ 47 :: (x::xs).reverse = (buf ++ 47 :: xs.reverse) ++ [x] := by simp
    rw [eq] at h used
    obtain ⟨u,hu,n,ptr⟩ := popOne l h used pos
    rw [ite_eq_right neq] at hu
    exact ih (fun m => no (List.mem_cons_of_mem _ m)) hu n ptr

private theorem parentPart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x88a)
    (ok : PrefixOK buf) (size : buf.length < 262)
    (used : gpr t 8 = BitVec.ofNat 64 buf.length) (pos : gpr t 15 = stop) :
    PartExit s raw stop (appendPart buf [46,46]) := by
  rw [appendPart,ite_eq_right (by decide),ite_eq_left (by decide)]
  obtain ⟨a,pa,ga⟩ := x88a h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x88f pa
  obtain ⟨u,pu,gu⟩ := x893 pb
  rw [fb,show gpr a 8 = BitVec.ofNat 64 buf.length by rw [ga]; exact used,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at pu
  by_cases low : buf.length ≤ 5
  · rw [decide_eq_true (show buf.length < 6 by omega)] at pu
    rw [ite_eq_left low]
    have hu : PathAt s u raw buf 0x8cb := by
      apply h.move pu
      all_goals rw [gu,gb,ga]; rfl
    exact badComponent hu (by rw [octet,gu,gb,ga]; rfl)
  · rw [decide_eq_false (show ¬buf.length < 6 by omega)] at pu
    rw [ite_eq_right low]
    have hu : PathAt s u raw buf 0x895 := by
      apply h.move pu
      all_goals rw [gu,gb,ga]; rfl
    obtain ⟨pre,tail,eq,no,_⟩ := prefixSplit ok (by omega)
    rw [eq,trimParent_eq _ no]
    refine popLoop l (t := u) (part := tail.reverse) (by simpa using no) ?_ ?_ ?_
    · rw [List.reverse_reverse,← eq]; exact hu
    · rw [List.reverse_reverse,← eq,gu,gb,ga]; exact used
    · rw [gu,gb,ga]; exact pos

omit [Bindings] in
private theorem eqDot (x : UInt8) : (x.toBitVec == 46) = decide (x = 46) := octetEq x 46

private theorem onePart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x872)
    (r : PartRegs t raw buf [x] stop) (count : gpr t 9 = BitVec.ofNat 64 [x].length)
    (size : buf.length < 262) (first : octet t 1 = x.toBitVec) :
    PartExit s raw stop (appendPart buf [x]) := by
  obtain ⟨a,pa,ga⟩ := x872 h.toSite.tracked
  obtain ⟨b,pb,gb,fb⟩ := x877 pa
  obtain ⟨d,pd,gd⟩ := x87a pb
  rw [fb,show octet a 1 = x.toBitVec by rw [octet,ga]; exact first,eqDot] at pd
  by_cases hit : x = 46
  · rw [decide_eq_true hit] at pd
    obtain ⟨e,pe,ge⟩ := x87c pd
    obtain ⟨u,pu,gu⟩ := x8cb pe
    have hu : PathAt s u raw buf 0x8ce := by
      apply h.move pu
      all_goals rw [gu,ge,gd,gb,ga]; rfl
    rw [appendPart,ite_eq_left (.inr (by rw [hit]))]
    apply continuePart hu
    · rw [octet,gu,ge,gd,gb,ga]; change (2#8) &&& 1 = 0; decide
    · rw [gu,ge,gd,gb,ga]; exact r.used
    · rw [gu,ge,gd,gb,ga]; exact r.pos
  · rw [decide_eq_false hit] at pd
    have hd : PathAt s d raw buf 0x8ae := by
      apply h.move pd
      all_goals rw [gd,gb,ga]; rfl
    refine ordinaryPart l hd ?_ (by rw [gd,gb,ga]; exact count) size (by simp) (by simp [hit]) (by simp)
    constructor
    · rw [gd,gb,ga]; exact r.used
    · rw [gd,gb,ga]; exact r.neg
    · rw [gd,gb,ga]; exact r.src
    · rw [gd,gb,ga]; exact r.pos

omit [StackModel σ] in
private theorem secondByte (l : PathLayout s raw root) (h : PathAt s t raw buf i)
    (src : InTemp raw (gpr t 14) [x,y]) :
    DataReadable t (gpr t 14 + 1) 1 ∧ memLoad t.external (gpr t 14 + 1) 8 = y.toBitVec := by
  obtain ⟨pre,tail,eq,ptr⟩ := src
  have bytes := (l.view h.writes).input.src
  rw [eq,List.append_assoc,List.append_assoc] at bytes
  have data := bytes.cut (d := pre) (raw := [x,y] ++ (tail ++ [0]))
  rw [ptr]
  exact ⟨data.read 1 (by simp),resident8 data.data 1 (by simp)⟩

private theorem twoPart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x87e)
    (r : PartRegs t raw buf [x,y] stop) (count : gpr t 9 = BitVec.ofNat 64 [x,y].length)
    (ok : PrefixOK buf) (size : buf.length < 262) (first : octet t 1 = x.toBitVec) :
    PartExit s raw stop (appendPart buf [x,y]) := by
  obtain ⟨a,pa,ga,fa⟩ := x87e h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x881 pa
  rw [fa,first,eqDot] at pb
  have main : ∀ u : X86.State σ, Cursor toolArgsCode t u 0x8ae → gpr u = gpr t →
      [x,y] ≠ [46,46] → PartExit s raw stop (appendPart buf [x,y]) := by
    intro u pu gu neq
    have hu : PathAt s u raw buf 0x8ae := h.move pu (by rw [gu]) (by rw [gu]) (by rw [gu]) (by rw [gu])
    refine ordinaryPart l hu ?_ (by rw [gu,count]) size (by simp) (by simp) neq
    exact ⟨by rw [gu,r.used],by rw [gu,r.neg],by rw [gu]; exact r.src,by rw [gu,r.pos]⟩
  by_cases hit : x = 46
  · rw [decide_eq_true hit] at pb
    have hb : PathAt s b raw buf 0x883 := h.move pb (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
    obtain ⟨rd,val⟩ := secondByte l hb (x := x) (y := y) (by rw [gb,ga]; exact r.src)
    obtain ⟨d,pd,gd,fd⟩ := x883 pb rd
    obtain ⟨u,pu,gu⟩ := x888 pd
    rw [fd,val,eqDot] at pu
    by_cases next : y = 46
    · rw [decide_eq_true next] at pu
      rw [hit,next]
      have hu : PathAt s u raw buf 0x88a := by
        apply h.move pu
        all_goals rw [gu,gd,gb,ga]
      exact parentPart l hu ok size (by rw [gu,gd,gb,ga,r.used]) (by rw [gu,gd,gb,ga,r.pos])
    · rw [decide_eq_false next] at pu
      exact main u pu (by rw [gu,gd,gb,ga]) (by simp [next])
  · rw [decide_eq_false hit] at pb
    exact main b pb (by rw [gb,ga]) (by simp [hit])

private theorem classifyPart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x860)
    (r : PartRegs t raw buf (x::xs) stop) (ok : PrefixOK buf) (size : buf.length < 262)
    (first : octet t 1 = x.toBitVec) : PartExit s raw stop (appendPart buf (x::xs)) := by
  obtain ⟨a,pa,ga⟩ := x860 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x863 pa
  have nr : gpr b 9 = BitVec.ofNat 64 (x::xs).length := by
    rw [gb,ga,r.neg]
    exact BitVec.neg_neg
  have hb : PathAt s b raw buf 0x866 := by
    apply h.move pb
    all_goals rw [gb,ga]; rfl
  have rb : PartRegs b raw buf (x::xs) stop :=
    ⟨by rw [gb,ga]; exact r.used,by rw [gb,ga]; exact r.neg,
     by rw [gb,ga]; exact r.src,by rw [gb,ga]; exact r.pos⟩
  have firstb : octet b 1 = x.toBitVec := by rw [octet,gb,ga]; exact first
  have small : (x::xs).length < 2^64 := by
    obtain ⟨pre,tail,eq,_⟩ := r.src
    have n := l.size
    rw [eq,List.length_append,List.length_append] at n
    omega
  obtain ⟨d,pd,gd,fd⟩ := x866 hb.toSite.tracked
  obtain ⟨e,pe,ge⟩ := x86a pd
  rw [fd,nr,show (2 : Word) = BitVec.ofNat 64 2 by rfl,smallCount _ _ small (by decide)] at pe
  by_cases two : (x::xs).length = 2
  · rw [beq_iff_eq.mpr two] at pe
    have he : PathAt s e raw buf 0x87e := hb.move pe (by rw [ge,gd]) (by rw [ge,gd]) (by rw [ge,gd]) (by rw [ge,gd])
    cases xs with
    | nil => simp at two
    | cons y ys =>
      have emp : ys = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at two; omega)
      subst ys
      apply twoPart l he _ (by rw [ge,gd,nr]) ok size (by rw [octet,ge,gd]; exact firstb)
      exact ⟨by rw [ge,gd,rb.used],by rw [ge,gd,rb.neg],by rw [ge,gd]; exact rb.src,by rw [ge,gd,rb.pos]⟩
  · rw [beq_eq_false_iff_ne.mpr two] at pe
    obtain ⟨f,pf,gf,ff⟩ := x86c pe
    obtain ⟨u,pu,gu⟩ := x870 pf
    rw [ff,ge,gd,nr,show (1 : Word) = BitVec.ofNat 64 1 by rfl,smallCount _ _ small (by decide)] at pu
    have ru : PartRegs u raw buf (x::xs) stop :=
      ⟨by rw [gu,gf,ge,gd,rb.used],by rw [gu,gf,ge,gd,rb.neg],
       by rw [gu,gf,ge,gd]; exact rb.src,by rw [gu,gf,ge,gd,rb.pos]⟩
    by_cases one : (x::xs).length = 1
    · rw [beq_iff_eq.mpr one] at pu
      have emp : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at one; omega)
      subst xs
      have hu : PathAt s u raw buf 0x872 := by
        apply hb.move pu
        all_goals rw [gu,gf,ge,gd]
      exact onePart l hu ru (by rw [gu,gf,ge,gd,nr]) size (by rw [octet,gu,gf,ge,gd]; exact firstb)
    · rw [beq_eq_false_iff_ne.mpr one] at pu
      have hu : PathAt s u raw buf 0x8ae := by
        apply hb.move pu
        all_goals rw [gu,gf,ge,gd]
      exact ordinaryPart l hu ru (by rw [gu,gf,ge,gd,nr]) size (by simp)
        (fun eq => one (by rw [eq]; rfl)) (fun eq => two (by rw [eq]; rfl))

omit [Bindings] in
private theorem delimiterTests : ∀ x : UInt8,
    (((x.toBitVec.setWidth 64).setWidth 32 == 0) = decide (x = 0)) ∧
    (((x.toBitVec.setWidth 64).setWidth 32 == 47) = decide (x = 47)) := by decide

private structure KeptCount (t u : X86.State σ) : Prop where
  mem : u.external = t.external
  val : gpr u 0 = gpr t 0
  first : gpr u 1 = gpr t 1
  used : gpr u 8 = gpr t 8
  start : gpr u 14 = gpr t 14
  ptr : gpr u 15 = gpr t 15

omit [StackModel σ] in
private theorem scanByte (h : PathAt s t raw buf 0x84b) (input : CStringAt t (gpr t 15) xs) :
    ∃ u, PathAt s u raw buf (if xs.headD 0 = 0 ∨ xs.headD 0 = 47 then 0x860 else 0x858) ∧
      KeptCount t u := by
  obtain ⟨a,pa,ga⟩ := x84b h.toSite.tracked input.byte.1
  obtain ⟨b,pb,gb,fb⟩ := x84f pa
  obtain ⟨d,pd,gd⟩ := x851 pb
  have val : dword a 2 = ((xs.headD 0).toBitVec.setWidth 64).setWidth 32 := by
    rw [dword,ga,input.byte.2]; rfl
  rw [fb,val,(delimiterTests _).1] at pd
  by_cases nul : xs.headD 0 = 0
  · rw [decide_eq_true nul] at pd
    rw [ite_eq_left (.inl nul)]
    refine ⟨d,h.move pd ?_ ?_ ?_ ?_,⟨pd.mem,?_,?_,?_,?_,?_⟩⟩
    all_goals rw [gd,gb,ga]; rfl
  · rw [decide_eq_false nul] at pd
    obtain ⟨e,pe,ge,fe⟩ := x853 pd
    obtain ⟨u,pu,gu⟩ := x856 pe
    rw [fe,show dword d 2 = dword a 2 by rw [dword,gd,gb]; rfl,val,(delimiterTests _).2] at pu
    simp only [decide_eq_true_eq] at pu
    simp only [nul,false_or]
    refine ⟨u,h.move pu ?_ ?_ ?_ ?_,⟨pu.mem,?_,?_,?_,?_,?_⟩⟩
    all_goals rw [gu,ge,gd,gb,ga]; rfl

private theorem countPart {addr : Word} {tail : Bytes}
    (term : tail.headD 0 = 0 ∨ tail.headD 0 = 47)
    (no : 47 ∉ part) (h : PathAt s t raw buf 0x84b)
    (input : CStringAt t (gpr t 15) (part ++ tail)) (ptr : gpr t 15 = bump addr k)
    (val : gpr t 0 = -BitVec.ofNat 64 k) :
    ∃ u, PathAt s u raw buf 0x860 ∧ gpr u 0 = -BitVec.ofNat 64 (k + part.length) ∧
      gpr u 1 = gpr t 1 ∧ gpr u 8 = gpr t 8 ∧ gpr u 14 = gpr t 14 ∧
      gpr u 15 = bump addr (k + part.length) := by
  induction part generalizing t k with
  | nil =>
    rw [List.nil_append] at input
    obtain ⟨u,hu,r⟩ := scanByte h input
    rw [ite_eq_left term] at hu
    exact ⟨u,hu,r.val.trans val,r.first,r.used,r.start,r.ptr.trans ptr⟩
  | cons x xs ih =>
    rw [List.cons_append] at input
    obtain ⟨a,ha,r⟩ := scanByte h input
    have clean : x ≠ 0 := fun eq => input.clean (by rw [eq]; simp)
    have sep : x ≠ 47 := fun eq => no (by rw [eq]; simp)
    rw [List.headD_cons,ite_eq_right (not_or.mpr ⟨clean,sep⟩)] at ha
    obtain ⟨b,pb,gb⟩ := x858 ha.toSite.tracked
    obtain ⟨d,pd,gd⟩ := x85b pb
    obtain ⟨e,pe,ge⟩ := x85e pd
    have he : PathAt s e raw buf 0x84b := by
      apply ha.move pe
      all_goals rw [ge,gd,gb]; rfl
    have next : gpr e 15 = gpr t 15 + 1 := by rw [ge,gd,gb,r.ptr]; rfl
    have rd : CStringAt e (gpr e 15) (xs ++ tail) := by
      rw [next]
      exact input.next (pe.mem.trans r.mem)
    have dec : gpr e 0 = -BitVec.ofNat 64 (k+1) := by
      rw [ge,gd,gb]
      change gpr a 0 - 1 = _
      rw [r.val,val,BitVec.ofNat_add,BitVec.neg_add]
      rfl
    obtain ⟨u,hu,v,f,n,start,p⟩ := ih (fun m => no (List.mem_cons_of_mem _ m)) he rd
      (k := k+1) (by rw [next,ptr,bump_add]; rfl) dec
    rw [List.length_cons,show k + (xs.length + 1) = k+1+xs.length by omega]
    refine ⟨u,hu,v,?_,?_,?_,p⟩
    · rw [f,ge,gd,gb]; exact r.first
    · rw [n,ge,gd,gb]; exact r.used
    · rw [start,ge,gd,gb]; exact r.start

variable {pre tail : Bytes}

omit [StackModel σ] in
private theorem tempSuffix (l : PathLayout s raw root) (h : PathAt s t raw buf i)
    (eq : raw = pre ++ xs) : CStringAt t (bump tempPtr pre.length) xs := by
  obtain ⟨src,clean⟩ := (l.view h.writes).input
  rw [eq,List.append_assoc] at src
  rw [eq] at clean
  exact ⟨src.cut,fun m => clean (List.mem_append_right _ m)⟩

private theorem nextPart (l : PathLayout s raw root) (h : PathAt s t raw buf 0x846)
    (eq : raw = pre ++ (x::xs) ++ tail) (no : 47 ∉ x::xs)
    (term : tail.headD 0 = 0 ∨ tail.headD 0 = 47)
    (used : gpr t 8 = BitVec.ofNat 64 buf.length) (ptr : gpr t 14 = bump tempPtr pre.length)
    (ok : PrefixOK buf) (size : buf.length < 262) (first : octet t 1 = x.toBitVec) :
    PartExit s raw (bump tempPtr (pre ++ (x::xs)).length) (appendPart buf (x::xs)) := by
  obtain ⟨a,pa,ga⟩ := x846 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x848 pa
  have hb : PathAt s b raw buf 0x84b := by
    apply h.move pb
    all_goals rw [gb,ga]; rfl
  have addr : gpr b 15 = bump tempPtr pre.length := by rw [gb,ga]; exact ptr
  have src : CStringAt b (gpr b 15) ((x::xs) ++ tail) := by
    rw [addr]
    exact tempSuffix l hb (by rw [eq,List.append_assoc])
  obtain ⟨u,hu,v,f,n,start,p⟩ := countPart term no hb src (addr := bump tempPtr pre.length) (k := 0)
    (by rw [addr]; simp [bump]) (by rw [gb,ga,BitVec.xor_self]; rfl)
  refine classifyPart l hu ⟨?_,?_,?_,?_⟩ ok size ?_
  · rw [n,gb,ga]; exact used
  · rw [Nat.zero_add] at v; exact v
  · exact ⟨pre,tail,eq,by rw [start,gb,ga]; exact ptr⟩
  · rw [p,List.length_append,Nat.zero_add,bump_add]
  · rw [octet,f,gb,ga]; exact first

omit [Bindings] in
private theorem splitFront (xs : Bytes) :
    ∃ (part tail : Bytes) (more : List Bytes), xs = part ++ tail ∧ 47 ∉ part ∧
      (tail.headD 0 = 0 ∨ tail.headD 0 = 47) ∧ xs.splitOn 47 = part :: more ∧
      ∀ buf, more.foldlM appendPart buf = (tail.splitOn 47).foldlM appendPart buf := by
  induction xs with
  | nil => exact ⟨[],[],[],rfl,by simp,.inl rfl,by simp [List.splitOn_nil],fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases sep : x = 47
    · subst x
      refine ⟨[],47::xs,xs.splitOn 47,rfl,by simp,.inr rfl,rfl,?_⟩
      intro b
      rw [List.splitOn_cons_eq_ite_modifyHead]
      rfl
    · rw [beq_eq_false_iff_ne.mpr sep]
      obtain ⟨part,tail,more,eq,no,last,parts,fold⟩ := ih
      exact ⟨x::part,tail,more,by rw [eq]; rfl,by simp [Ne.symm sep,no],last,by rw [parts]; rfl,fold⟩

private def pathFold (root : Bool) (buf xs : Bytes) :=
  ((xs.splitOn 47).foldlM appendPart buf).bind (finishBuffer root)

omit [Bindings] in
private theorem pathFold_slash : pathFold root buf (47::xs) = pathFold root buf xs := by
  unfold pathFold
  rw [List.splitOn_cons_eq_ite_modifyHead]
  rfl

omit [Bindings] in
private theorem pathFold_part (neq : x ≠ 47) (xs : Bytes) :
    ∃ part tail : Bytes, xs = part ++ tail ∧ 47 ∉ x::part ∧
      (tail.headD 0 = 0 ∨ tail.headD 0 = 47) ∧
      ∀ buf, pathFold root buf (x::xs) =
        (appendPart buf (x::part)).bind (fun next => pathFold root next tail) := by
  obtain ⟨part,tail,more,eq,no,last,parts,fold⟩ := splitFront xs
  refine ⟨part,tail,eq,by simp [Ne.symm neq,no],last,?_⟩
  intro b
  unfold pathFold
  rw [List.splitOn_cons_eq_ite_modifyHead,beq_eq_false_iff_ne.mpr neq,parts]
  change ((appendPart b (x::part) >>= fun next => more.foldlM appendPart next).bind (finishBuffer root)) = _
  cases res : appendPart b (x::part) with
  | none => rfl
  | some v => exact congrArg (fun opt => Option.bind opt (finishBuffer root)) (fold v)

omit [StackModel σ] [DataModel σ] in
private theorem pathTop (h : PathAt s t raw buf 0x825)
    (n : gpr t 8 = BitVec.ofNat 64 buf.length) (pos : gpr t 15 = stop) :
    ∃ u, PathAt s u raw buf 0x830 ∧ gpr u 8 = BitVec.ofNat 64 buf.length ∧ gpr u 14 = stop := by
  obtain ⟨a,pa,ga⟩ := x825 h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x828 pa
  refine ⟨b,h.move pb ?_ ?_ ?_ ?_,?_,?_⟩
  · rw [gb,ga]; rfl
  · rw [gb,ga]; rfl
  · rw [gb,ga]; rfl
  · rw [gb,ga]; rfl
  · rw [gb,ga]; exact n
  · rw [gb,ga]; exact pos

private theorem pathLoop (l : PathLayout s raw root) {fuel : Nat} (bound : xs.length < fuel)
    (h : PathAt s t raw buf 0x830) (eq : raw = pre ++ xs)
    (used : gpr t 8 = BitVec.ofNat 64 buf.length) (ptr : gpr t 14 = bump tempPtr pre.length)
    (ok : PrefixOK buf) (size : buf.length < 262) : PathDone s raw (pathFold root buf xs) := by
  induction fuel generalizing t buf pre xs with
  | zero => omega
  | succ fuel ih =>
    have input := tempSuffix l h eq
    rw [← ptr] at input
    obtain ⟨a,pa,ga⟩ := x830 h.toSite.tracked input.byte.1
    obtain ⟨b,pb,gb,fb⟩ := x834 pa
    obtain ⟨d,pd,gd⟩ := x837 pb
    have val : dword a 1 = ((xs.headD 0).toBitVec.setWidth 64).setWidth 32 := by
      rw [dword,ga,input.byte.2]; rfl
    rw [fb,val,(delimiterTests _).2] at pd
    by_cases sep : xs.headD 0 = 47
    · rw [decide_eq_true sep] at pd
      obtain ⟨e,pe,ge⟩ := x839 pd
      obtain ⟨u,pu,gu⟩ := x83c pe
      cases xs with
      | nil => exact (by decide : (0 : UInt8) ≠ 47) sep |>.elim
      | cons x xs =>
        rw [List.headD_cons] at sep
        subst x
        rw [pathFold_slash]
        have hu : PathAt s u raw buf 0x830 := by
          apply h.move pu
          all_goals rw [gu,ge,gd,gb,ga]; rfl
        refine ih (by simp only [List.length_cons] at bound; omega) hu
          (pre := pre ++ [47]) (by rw [eq]; simp) ?_ ?_ ok size
        · rw [gu,ge,gd,gb,ga]; exact used
        · rw [gu,ge,gd,gb,ga,List.length_append,bump_add]
          exact congrArg (· + (1 : Word)) ptr
    · rw [decide_eq_false sep] at pd
      obtain ⟨e,pe,ge,fe⟩ := x83e pd
      obtain ⟨f,pf,gf⟩ := x840 pe
      rw [fe,show dword d 1 = dword a 1 by rw [dword,gd,gb]; rfl,val,(delimiterTests _).1] at pf
      cases xs with
      | nil =>
        have hf : PathAt s f raw buf 0x942 := by
          apply h.move pf
          all_goals rw [gf,ge,gd,gb,ga]; rfl
        exact finishPath l hf (by rw [gf,ge,gd,gb,ga]; exact used) size
      | cons x xs =>
        have clean : x ≠ 0 := fun z => input.clean (by rw [z]; simp)
        rw [List.headD_cons,decide_eq_false clean] at pf
        have hf : PathAt s f raw buf 0x846 := by
          apply h.move pf
          all_goals rw [gf,ge,gd,gb,ga]; rfl
        obtain ⟨part,tail,split,no,last,fold⟩ := pathFold_part (root := root) (x := x) sep xs
        have decomp : raw = pre ++ (x::part) ++ tail := by rw [eq,split,List.append_assoc,List.cons_append]
        have exit := nextPart l hf decomp no last (by rw [gf,ge,gd,gb,ga]; exact used)
          (by rw [gf,ge,gd,gb,ga]; exact ptr) ok size
          (by rw [octet,gf,ge,gd,gb,ga,input.byte.2]; exact octet_wide _)
        rw [fold]
        cases action : appendPart buf (x::part) with
        | none => rw [action] at exit; exact exit
        | some next =>
          rw [action] at exit
          obtain ⟨a,ha,n,p⟩ := exit
          obtain ⟨u,hu,nu,pu⟩ := pathTop ha n p
          obtain ⟨valid,fit⟩ := prefixNext ok size action
          rw [split,List.length_cons,List.length_append] at bound
          exact ih (by omega) hu decomp nu pu valid fit

omit [StackModel σ] in
private theorem tempByte (input : CStringAt t tempPtr raw) :
    DataReadable t 0x10000c0c0 1 ∧ memLoad t.external 0x10000c0c0 8 = (raw.headD 0).toBitVec := by
  obtain ⟨rd,val⟩ := input.byte
  exact ⟨rd,val⟩

private theorem pathSeed (l : PathLayout s (x::xs) root) (h : PathAt s t (x::xs) [] 0x7fd) :
    PathDone s (x::xs) (pathFold root (if x = 47 then [] else [47,119,111,114,107]) (x::xs)) := by
  obtain ⟨a,wa⟩ := x7fd h.toSite (by rw [h.bp]; exact (l.view h.writes).first)
  have ha := h.store l wa (next := [47,119,111,114]) (by rw [wa.mem,h.bp]; exact h.writes.word)
  obtain ⟨b,pb,gb⟩ := x807 ha.toSite.tracked
  obtain ⟨rd,val⟩ := tempByte ((l.view ha.writes).input.move pb.mem)
  obtain ⟨d,pd,gd,fd⟩ := x809 pb rd
  have hd : PathAt s d (x::xs) [47,119,111,114] 0x810 := by
    apply ha.move pd
    all_goals rw [gd,gb]; rfl
  obtain ⟨e,we,fe⟩ := x810 hd.toSite (by rw [hd.bp]; exact (l.view hd.writes).letter)
  have he := hd.store l we (next := [47,119,111,114,107]) (by rw [we.mem,hd.bp]; exact hd.writes.letter)
  obtain ⟨f,pf,gf⟩ := x817 he.toSite.tracked
  obtain ⟨g,pg,gg⟩ := x81a pf
  obtain ⟨m,pm,gm⟩ := x81e pg
  have hm : PathAt s m (x::xs) [47,119,111,114,107] 0x825 := by
    apply he.move pm
    all_goals rw [gm,gg,gf]; rfl
  have flag : cond e 5 = !decide (x = 47) := by
    rw [fe,fd,val,List.headD_cons]; exact congrArg (!·) (octetEq x 47)
  have n : gpr m 8 = BitVec.ofNat 64 (if x = 47 then 0 else 5) := by
    rw [gm,gg,gf,flag,we.regs,gd,gb,BitVec.xor_self]
    by_cases sep : x = 47
    · rw [decide_eq_true sep,ite_eq_left sep]
      change mergeGPR 8 0 0 + (mergeGPR 8 0 0 <<< 2) + 0 = 0#64
      decide
    · rw [decide_eq_false sep,ite_eq_right sep]
      change mergeGPR 8 1 0 + (mergeGPR 8 1 0 <<< 2) + 0 = 5#64
      decide
  have pos : gpr m 15 = bump tempPtr ([] : Bytes).length := by rw [gm]; rfl
  by_cases sep : x = 47
  · rw [ite_eq_left sep] at n ⊢
    have start : PathAt s m (x::xs) [] 0x825 :=
      ⟨hm.toSite,hm.walk,.truncate (buf := []) (suffix := [47,119,111,114,107]) hm.writes,hm.sp,hm.bp,hm.bx,hm.hold⟩
    obtain ⟨u,hu,nu,pu⟩ := pathTop start n pos
    exact pathLoop l (Nat.lt_succ_self _) hu (pre := []) rfl nu pu (.inl rfl) (by decide)
  · rw [ite_eq_right sep] at n ⊢
    obtain ⟨u,hu,nu,pu⟩ := pathTop hm n pos
    exact pathLoop l (Nat.lt_succ_self _) hu (pre := []) rfl nu pu (.inr ⟨_,rfl⟩) (by decide)

private theorem pathInit (l : PathLayout s (x::xs) root) (h : PathAt s t (x::xs) [] 0x7ea) :
    PathDone s (x::xs) (pathFold root (if x = 47 then [] else [47,119,111,114,107]) (x::xs)) := by
  obtain ⟨a,pa,ga⟩ := x7ea h.toSite.tracked
  obtain ⟨b,pb,gb⟩ := x7ef pa
  obtain ⟨d,pd,gd⟩ := x7f6 pb
  have hd : PathAt s d (x::xs) [] 0x7f8 := by
    apply h.move pd
    all_goals rw [gd,gb,ga]; rfl
  have stack : pushAddr d = pushAddr s := congrArg (· - (8 : Word)) hd.sp
  obtain ⟨m,push⟩ := ToolsTrace.direct hd.toSite (by rw [stack]; exact (l.view hd.writes).call)
    0xf20 0x7fd 0x723 rfl rfl rfl rfl (by decide)
  have frame := hd.invoke push
  have dst : gpr m 7 = scratch s := by
    rw [push.keep 7 (by decide),gd,gb,ga]; exact congrArg (· + (-384#64)) h.bp
  obtain ⟨code,layout⟩ := l.init hd.writes frame dst
  have zero : octet m 6 = 0 := by rw [octet,push.keep 6 (by decide),gd,BitVec.xor_self]; rfl
  have cnt : gpr m 2 = BitVec.ofNat 64 (List.replicate 262 (0 : UInt8)).length := by
    rw [push.keep 2 (by decide),gd,gb,ga,List.length_replicate]; rfl
  obtain ⟨u,ret⟩ := memset_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ layout
    (by intro c mem; rw [(List.mem_replicate.mp mem).2,zero]; rfl) cnt (by rw [List.length_replicate]; decide)
  have writes : PathWrites s (x::xs) [] u.external := by
    rw [ret.mem,List.length_replicate]
    exact hd.writes.clear frame dst
  exact pathSeed l (hd.back l push ret writes).1

private theorem runNonempty (l : PathLayout s (x::xs) root) (h : PathAt s t (x::xs) [] 0x7d2)
    (zero : dword t 12 = 0) : PathDone s (x::xs) (pathBytes root (x::xs)) := by
  obtain ⟨a,pa,ga⟩ := x7d2 h.toSite.tracked
  have ha : PathAt s a (x::xs) [] 0x7d9 := by
    apply h.move pa
    all_goals rw [ga]; rfl
  have stack : pushAddr a = pushAddr s := congrArg (· - (8 : Word)) ha.sp
  obtain ⟨b,push⟩ := ToolsTrace.direct ha.toSite (by rw [stack]; exact (l.view ha.writes).call)
    0xf70 0x7de 0x792 rfl rfl rfl rfl (by decide)
  have frame := ha.invoke push
  have arg : gpr b 7 = tempPtr := by rw [push.keep 7 (by decide),ga]; rfl
  obtain ⟨code,layout,input⟩ := l.len ha.writes frame arg
  obtain ⟨d,ret⟩ := strlen_ret_traced ⟨push.ready,push.rip,h.wide,code⟩ layout input
  have writes : PathWrites s (x::xs) [] d.external := by rw [ret.mem]; exact ha.writes.frame frame
  obtain ⟨hd,keep⟩ := ha.back l push ret writes
  obtain ⟨e,pe,ge,fe⟩ := x7de hd.toSite.tracked
  obtain ⟨u,pu,gu⟩ := x7e4 pe
  rw [fe,ret.value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l.size] at pu
  by_cases fit : (x::xs).length ≤ 255
  · rw [decide_eq_true fit] at pu
    have hu : PathAt s u (x::xs) [] 0x7ea := hd.move pu (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge])
    have initial : (if (x::xs).head? == some 47 then ([] : Bytes) else [47,119,111,114,107]) =
        (if x = 47 then [] else [47,119,111,114,107]) := by simp
    rw [pathBytes,decide_eq_false (show ¬ (x::xs).length ≥ 256 by omega),initial]
    exact pathInit l hu
  · rw [decide_eq_false fit] at pu
    have hu : PathAt s u (x::xs) [] 0x989 := hd.move pu (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge])
    rw [pathBytes,decide_eq_true (show (x::xs).length ≥ 256 by omega)]
    exact hu.bad (by rw [dword,gu,ge,keep 12 (by decide),ga]; exact zero)

theorem path_steps (l : PathLayout s raw root) (h : Binary.Site toolArgsCode s 0x7c1)
    (zero : dword s 12 = 0) :
    ∃ t n, Steps s t n ∧ PathExit s t raw (pathBytes root raw) := by
  suffices result : PathDone s raw (pathBytes root raw) by
    obtain ⟨u,hu⟩ := result
    obtain ⟨n,p⟩ := hu.walk
    exact ⟨u,n,p,hu⟩
  obtain ⟨rd,val⟩ := tempByte l.input
  obtain ⟨a,pa,ga,fa⟩ := x7c1 h.tracked rd
  obtain ⟨b,pb,gb⟩ := x7c8 pa
  rw [fa,val,byteEq] at pb
  cases raw with
  | nil =>
    exact pathBad pb.toSite (.ofLocal pb.route) (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
      (by rw [dword,gb,ga]; exact zero) (.inl pb.mem)
  | cons x xs =>
    have nz : x ≠ 0 := fun eq => l.input.clean (by rw [eq]; simp)
    rw [List.headD_cons,decide_eq_false nz] at pb
    obtain ⟨d,w⟩ := x7ce pb.toSite (by rw [gb,ga]; exact (Binary.Change.still
      (lo := 0) (hi := 0) pb.mem).write l.save)
    have wr : PathWrites s (x::xs) [] d.external := by
      rw [w.mem,gb,ga,pb.mem]
      exact .start
    have hd : PathAt s d (x::xs) [] 0x7d2 :=
      ⟨⟨w.ready,w.rip,h.wide,(l.view wr).code⟩,(ParserRoute.ofLocal pb.route).join (.one pb.rip w.trace),wr,
       by rw [w.regs,gb,ga],by rw [w.regs,gb,ga],by rw [w.regs,gb,ga],by rw [w.regs,gb,ga]⟩
    exact runNonempty l hd (by rw [dword,w.regs,gb,ga]; exact zero)

theorem path_matches_resolve (l : PathLayout s raw root) (h : Binary.Site toolArgsCode s 0x7c1)
    (zero : dword s 12 = 0) (valid : text raw = true) :
    ∃ t n, Steps s t n ∧ PathExit s t raw ((path root raw).map (fun p => p.bytes ++ [0])) := by
  rw [← pathBytes_eq valid root]
  exact path_steps l h zero

theorem path_machine_work_confined (l : PathLayout s raw root) (h : Binary.Site toolArgsCode s 0x7c1)
    (zero : dword s 12 = 0) (valid : text raw = true) :
    ∃ t n, Steps s t n ∧ PathExit s t raw (pathBytes root raw) ∧
      (gpr t 12 = 1 → ∃ dest, ByteSource t (gpr s 0) dest ∧ Canonical root dest) := by
  obtain ⟨u,n,p,exit⟩ := path_steps l h zero
  refine ⟨u,n,p,exit,?_⟩
  intro one
  cases eq : pathBytes root raw with
  | none =>
    have bad := exit.flag
    rw [eq,one] at bad
    exact (by decide : (1 : Word) ≠ 0) bad |>.elim
  | some dest =>
    rw [eq] at exit
    exact ⟨dest,exit.memory.1,pathBytes_work_confined valid eq⟩

end InlinedPath

end JobChannel.HTTPS.Agent.ToolsArgs
