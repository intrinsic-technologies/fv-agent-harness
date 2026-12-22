import Harness.Proofs.ServiceDecodeLexValue

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Atom
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools _root_.JobChannel.HTTPS.Agent.ServiceElf.History
open Provider (Token Value)

variable {xs tail pad rest : Bytes} {n k : Nat} {b : UInt8} {o : Output}

theorem containerSound (valid : text (b::tail) = true)
    (kind : (b = 123 ∧ k = 1) ∨ (b = 91 ∧ k = 2)) :
    Sound (b::tail) (container k tail) := by
  have shape : k = 1 ∨ k = 2 := kind.imp And.right And.right
  have head : Segment [b] [opener k] := by
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩
  have after : text tail = true := cutASCII (pre := [b]) valid
    (by rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  obtain ⟨pad,parts,w,utf⟩ := padSplit after
  have first : Segment (b::pad) [opener k] := head.append (spacesOnly w)
  have whole : b::tail = (b::pad) ++ ws tail := by rw [List.cons_append,← parts]
  let v := if k = 1 then Value.obj [] else Value.arr []
  have tag : Meaning k none v := by
    unfold v
    rcases shape with rfl|rfl <;> constructor <;> simp
  unfold container
  dsimp only
  split
  next close =>
    have h : ws tail = Close.delimiter k :: (ws tail).tail := by
      cases eq : ws tail with
      | nil => rw [eq] at close; contradiction
      | cons c cs => rw [eq,List.head?_cons] at close; rw [Option.some.inj close]; rfl
    have suffix : text (ws tail).tail = true :=
      cutASCII (pre := [Close.delimiter k]) (by rw [List.singleton_append,← h]; exact utf)
        (by rcases shape with rfl|rfl <;> decide)
    have split : b::tail = ((b::pad) ++ [Close.delimiter k]) ++ (ws tail).tail := by
      rw [List.append_assoc,List.singleton_append,← h,← whole]
    obtain ⟨short,take,split⟩ := consumed split (by simp)
    have both : Segment ((b::pad) ++ [Close.delimiter k]) v.render := by
      unfold v
      rcases shape with rfl|rfl
      · have end_ : Segment [125] [.rightObj] :=
          ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩
        rw [ite_eq_left rfl,Value.render]
        exact first.append end_
      · have end_ : Segment [93] [.rightArr] :=
          ⟨by decide,fun _ _ _ _ h => .token (by intro bad; cases bad) rfl h⟩
        rw [ite_eq_right (by decide : (2 : Nat) ≠ 1),Value.render]
        exact first.append end_
    refine ⟨suffix,short,split,tag,by simp,fun _ => ?_⟩
    dsimp only
    rw [take]
    refine ⟨fun _ => ?_,.ofSegment both,?_,?_⟩
    · rcases shape with rfl|rfl
      · exact .obj (by simp) (by simp)
      · exact .arr (by simp)
    · intro eq
      exact ⟨by rw [ite_eq_left eq],both⟩
    · intro eq
      rw [ite_eq_right (by omega : k ≠ 1)]
  next =>
    obtain ⟨short,take,split⟩ := consumed whole (by simp)
    exact ⟨utf,short,split,tag,fun _ => ⟨shape,by dsimp only; rw [take]; exact first⟩,by simp⟩

theorem sound (valid : text xs = true) (len : xs.length ≤ n)
    (eq : parse n xs = some o) : Sound xs o := by
  cases xs with
  | nil => contradiction
  | cons b tail =>
    rw [parse] at eq
    split at eq
    · subst b
      obtain ⟨⟨bs,r⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact quotedSound valid len ok
    split at eq
    · cases eq; exact containerSound valid (.inr ⟨by assumption,rfl⟩)
    split at eq
    · cases eq; exact containerSound valid (.inl ⟨by assumption,rfl⟩)
    split at eq
    · obtain ⟨r,ok,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact literalSound valid (by assumption) ok
    · obtain ⟨⟨kind,count⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact numericSound valid ok

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Atom
