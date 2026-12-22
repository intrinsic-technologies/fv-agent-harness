import Harness.Proofs.Controller.DriveConstants

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

def Fixed (s t : X86.State σ) : Prop := Kept s t

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem Fixed.refl (s : X86.State σ) : Fixed s s := fun _ _ => rfl

theorem Fixed.same (p : Fixed s t) (e : gpr u = gpr t) : Fixed s u :=
  fun r h => by rw [e]; exact p r h

theorem Fixed.write {r : Reg} (p : Fixed s t) (e : gpr u = setReg (gpr t) r v)
    (free : r ∉ preserved := by decide) : Fixed s u := by
  intro j h
  have ne : j ≠ r := fun bad => free (bad ▸ h)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact p j h

theorem Fixed.then (p : Fixed s t) (q : Fixed t u) : Fixed s u := thenKept p q

theorem Fixed.bp (p : Fixed s t) : gpr t 5 = gpr s 5 := p 5 (by decide)

end

theorem unchanged (b : Buffer s d) (h : t.external = s.external) : Buffer t d :=
  b.later (.still (lo := bufferEnd) (hi := bufferEnd) h) (Nat.le_refl _) (by decide)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem oneByte (m : PhysicalMemory.read s.external x = some ch) :
    Resident s.external x [ch] := by
  intro i hi
  have z : i = 0 := by simpa using hi
  subst i
  rw [bump_zero]; exact m

end Writing

end JobChannel.Controller
