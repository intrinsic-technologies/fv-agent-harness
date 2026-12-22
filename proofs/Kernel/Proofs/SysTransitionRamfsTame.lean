import Kernel.Proofs.SysTransitionFillSlot
import Kernel.Proofs.SysTransitionRamfsPush
import Kernel.Proofs.SlotStackMemcpy

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {x : View}
  {Q : View → Prop}

theorem HighCert.ATrackT.journal_outside
    (h : HighCert.ATrackT C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    HighCert.ATrackT C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site priv ip g logz st tm _ ih =>
    exact .memory site priv ip g (fun s p v mem nw => (logz s p v mem nw).resolve_left nw) st tm ih

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x y z u v : View} {s ret d a vaddr : Addr} {i k n : Nat}

theorem pool_private (span : PoolSpan w vaddr a n) (j : Nat) (hj : j < n) :
    ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump j) := by
  intro hit
  have hs := UserRun.private_slot hit
  have b := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds 0).1
  have stop := span.stop
  have e : (a + bump j).toNat = a.toNat + j := addr_sum _ _ (by omega)
  have := hs.1
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
