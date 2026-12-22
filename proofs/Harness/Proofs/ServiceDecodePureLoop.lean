import Harness.Proofs.ServiceDecodePureAscend
import Harness.Proofs.ServiceDecodePendingHead
import Harness.Proofs.ServiceDecodeLex
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {raw key xs tail : Bytes} {book book' : Archive} {i j a n k stop limit : Nat}
  {r : Kid} {f : Parent} {fs : List Parent} {ks : List Kid} {o : Atom.Output} {again : Resume}

theorem Due.ready (h : Due raw book i j fs) (pos : Position raw j xs)
    (eq : nextKey raw.length xs fs = some (key,tail)) :
    Position raw (raw.length-tail.length) tail ∧
      Prepared raw book i (raw.length-tail.length) key fs := by
  cases fs with
  | nil =>
    rw [Due] at h
    obtain ⟨one,rfl⟩ := h
    rw [nextKey] at eq
    cases eq
    obtain ⟨_,atEnd,post,w⟩ := skipIntro pos
    rw [← atEnd]
    exact ⟨post,one,by simpa only [slice,List.drop_zero,Nat.sub_zero] using w⟩
  | cons f fs =>
    rw [Due] at h
    obtain ⟨g,family,up⟩ := h
    rw [nextKey] at eq
    obtain ⟨le,post,before⟩ := family.prepare g.kind pos eq
    exact ⟨post,g.move (fun _ _ => rfl) le,before,up⟩

theorem loopValid (raw : Bytes) (i fuel : Nat) :
    Continuation raw i (loop raw.length fuel) := by
  induction fuel generalizing i with
  | zero =>
    intro j book fs xs _ _ _
    exact True.intro
  | succ fuel ih =>
    intro j book fs xs depth pos due
    rw [loop]
    dsimp only
    cases eq : nextKey raw.length xs fs with
    | none => exact True.intro
    | some pair =>
      obtain ⟨key,tail⟩ := pair
      obtain ⟨here,wait⟩ := due.ready pos eq
      dsimp only
      cases read : Atom.parse raw.length tail with
      | none => exact True.intro
      | some o =>
        have ok := Atom.sound here.valid (by have := here.len; omega) read
        exact installValid (ih (i+1)) depth here wait ok

theorem planValid (valid : text raw = true) : Valid raw (plan raw) :=
  loopValid raw 1 65536 (fs := []) (book := emptyBook) (j := 0)
    (by decide) ⟨Nat.zero_add _,rfl,valid⟩ ⟨rfl,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
