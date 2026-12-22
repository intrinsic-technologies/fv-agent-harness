import Kernel.Proofs.NanoTimeWritten
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.NanoTimeSlotBulk

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {s ret tick : Addr} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b₀ b : PlatformState}

def Writable (u : Fin 16) (x : View) : Prop :=
  (destination x).toNat + 16 < 2^64 ∧
    Direct.UserCopy.Leaf.Allowed x.ram true u (destination x) (destination x + 16)

theorem writable_iff :
    Writable u x ↔ Direct.UserCopy.Access.result x.ram true u (destination x) 16 = 0 := by
  constructor
  · rintro ⟨fit,allowed⟩
    have size : (16 : Addr) ≠ 0 := by decide
    have bound : (destination x).toNat + (16 : Addr).toNat < 2^64 := fit
    rw [Direct.UserCopy.Access.result,ite_eq_right size,ite_eq_right (Nat.not_le.mpr bound),
      Direct.UserCopy.Leaf.result_eq _ _ _ (Direct.UserCopy.Access.nonempty size bound),
      ite_eq_left allowed]
  · intro good
    obtain ⟨fit,allowed,_⟩ := UserCopy.Bulk.accepted (by decide) good
    exact ⟨fit,allowed⟩

theorem Request.slot (r : Request u s ret x tick z) :
    UserCopy.Bulk.Request x.ram true u (destination x) 16 (s-72) 0x206e46 z := by
  obtain ⟨_,sel,src⟩ := r.entered
  exact ⟨CopyInput.bulk src r.stack,src.di.trans sel.proc,src.si.trans sel.dest,src.cx,r.layout,
    r.pages,r.low,r.high⟩

theorem scratch_addr (s : Addr) : s-72-16 = s-88 := by
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem return_addr (s : Addr) : s-72+80 = s+8 := by
  rw [show (80 : Addr) = 72+8 by decide,← BitVec.add_assoc,BitVec.sub_add_cancel]

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
