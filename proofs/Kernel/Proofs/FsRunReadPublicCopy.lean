import Kernel.Proofs.FsRunReadLookup
import Kernel.Proofs.HighCertPublicCopy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct.HighCert (OffKey)

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x y z u : View} {s ret d v a : Addr} {i n k : Nat}

def Stores (J : Addr → UInt8 → Prop) (d : Addr) (n : Nat) :=
  ∀ j, j < n → ∀ b, Workspace (d+bump j) ∨ J (d+bump j) b

theorem Stores.sub (h : Stores J d n) (j l : Nat) (fit : j+l ≤ n) :
    Stores J (d+bump j) l := by
  intro t lt b
  rw [BitVec.add_assoc,bump_add]
  exact h _ (by omega) b

theorem Stores.low (h : Inside Workspace d n) : Stores J d n :=
  fun j lt _ => .inl (h.byte j lt)

theorem Destination.offKey (hw : valid w) (dst : Destination x i s d) :
    OffKey w d (length x i) := by
  rcases dst.region with ⟨_,low⟩ | ⟨high,lo⟩
  · exact OffKey.low hw (Nat.le_trans low.1 (by decide))
  · intro j lt key
    have hi := high.hi
    have bound := (key_length hw).2.1
    have hit := (payload_iff hw 3 _).mp key
    unfold bump at hit
    rw [addr_sum _ _ (by omega)] at hit
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
