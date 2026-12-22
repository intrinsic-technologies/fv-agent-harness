import Kernel.Spec.Ena

namespace Kernel.Spec.Guarantees
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.PacketFilter

def SameAcceptedArrivals (accept : ByteArray → Bool)
    (rx₁ rx₂ : Nat → Option ByteArray) : Prop :=
  ∀ k : Nat,
    match rx₁ k, rx₂ k with
    | none, none => True
    | some f₁, some f₂ =>
      f₁.size = f₂.size ∧ (f₁ = f₂ ∨ (accept f₁ = false ∧ accept f₂ = false))
    | _, _ => False

def rxHandling (input : Ena.Input) (frame : ByteArray) : Ena.RxDescription :=
  input.nonHashDescription frame

def SameRxHandling (accept : ByteArray → Bool) (input : Nat → Ena.Input)
    (rx₁ rx₂ : Nat → Option ByteArray) : Prop :=
  SameAcceptedArrivals accept rx₁ rx₂ ∧
  ∀ k x y, rx₁ k = some x → rx₂ k = some y →
    rxHandling (input k) x = rxHandling (input k) y

end Kernel.Spec.Guarantees
