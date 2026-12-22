import Kernel.Proofs.HighCertBootGuard

namespace Kernel.Proofs.Direct.ProcRecovery.Cold.High
open X86.Machine Kernel.Spec Kernel.Spec.World Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem publicPresent {n : Nat} {x : View} {Q : View → Prop}
    (h : PC.High.Guard w D J n x Q) (p : Present x.ram) :
    PC.High.Guard w D J n x (fun y => Q y ∧ Present y.ram) :=
  PC.High.Guard.present h p

namespace Rules
variable {x : View} {Q R : View → Prop} {n k : Nat}

theorem ofDirect (h : LoaderBoundary.Direction.Guard n x Q) :
    PC.High.Guard w D J n x Q := .ofGuard h

theorem bind (h : PC.High.Guard w D J n x Q)
    (next : ∀ y, Q y → PC.High.Guard w D J k y R) :
    PC.High.Guard w D J (n+k) x R := h.bind next

theorem weaken (h : PC.High.Guard w D J n x Q) (f : ∀ y, Q y → R y) :
    PC.High.Guard w D J n x R := h.weaken f

theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → PC.High.Guard w D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    PC.High.Guard w D J (cost * left) x (I limit) :=
  PC.High.Guard.iterate I body left count h

end Rules
end Kernel.Proofs.Direct.ProcRecovery.Cold.High
