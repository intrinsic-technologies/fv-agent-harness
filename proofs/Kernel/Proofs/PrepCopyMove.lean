import Kernel.Proofs.PrepCopyMoveSites
import Kernel.Proofs.PrepCopyDirection
import Kernel.Proofs.PrepCopyBus

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def backwards (d a : Addr) : Bool := decide (a.toNat ≤ d.toNat)

def moveBody (rev : Bool) : Addr := if rev then 0x206ed0 else 0x206eb0

def moveStop (rev : Bool) (n : Nat) : Addr :=
  if rev then 0x206ee2 else if n = 0 then 0x206ee2 else 0x206ec0

def extra (rev : Bool) (n : Nat) := if rev then 0 else if n = 0 then 0 else 1

def moveCost (d a : Addr) (n : Nat) :=
  (7 + Bus.setup n) + (5*n + (extra (backwards d a) n + 2))

abbrev Move (x : View) (s d a : Addr) (n : Nat) (rev : Bool) :=
  Loop x s d d a n rev (moveBody rev) (moveStop rev n)

theorem move_order (d a : Addr) (n : Nat) : Ordered (backwards d a) d a n := by
  unfold Ordered backwards
  split <;> simp_all <;> omega

namespace Bus

variable {s ret d a : Addr} {n i : Nat} {x y : View} {rev : Bool}

end Bus
end Kernel.Proofs.Direct.PrepCopy
