import Kernel.Proofs.SlotPhysCopyPlan
import Kernel.Proofs.SlotCopyResult
import Kernel.Proofs.SlotClockPlan
import Kernel.Proofs.NanoTimeJournalError

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {s ret tick : Addr} {x y z : View}

theorem Request.failTail (r : Request u s ret x tick z) (low : ret.toNat < 2^30)
    (h : Fault s z y) : Cert 6 y (ErrorReturn s ret 0xfffffffffffffff2 x) := by
  have := r.stack.lo
  have := r.stack.hi
  have := r.stack.minus88
  obtain ⟨saved,r12,r13⟩ := r.restore
  have words := saved.frame r.stack (h.frame.mono (by
    intro p hp; unfold Window at *; omega))
  apply (SlotModel.NanoTime.Sys.restore r.stack low h.pc h.sp
    (h.r12.trans r12) (h.r13.trans r13) words).weaken
  intro a done
  refine ⟨⟨done.pc,?_,done.ax.trans h.ax,done.bx,done.bp,done.r12,done.r13,
    done.r14,done.r15⟩,?_,?_⟩
  · rw [done.sp,r.top,BitVec.add_assoc]; rfl
  · rw [done.ram]
    refine (r.frame.mono ?_).trans (h.frame.mono ?_)
    · rintro p ⟨inp,hp⟩
      exact ⟨inp,by unfold Window at *; omega⟩
    · rintro p ⟨_,hp⟩
      unfold Window at *
      omega
  · intro v
    rw [done.ram]
    refine (r.slots v).trans (h.frame.mono ?_)
    intro p hp
    have high := (UserState.slot_high hp).1
    unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
stack_read NanoTime.Sys.Request.failTail
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.Request.failTail
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {d : PlatformState} {l : Nat} {J : Addr → UInt8 → Prop} {C : Prop}
variable {u : Fin 16} {s ret tick : Addr} {x : View}

def CopyOutcome (u : Fin 16) (s ret : Addr) (x : View) (tick : Addr) (y : View) : Prop :=
  (Writable u x ∧ Delivered u s ret x tick y) ∨
    (¬ Writable u x ∧ ErrorReturn s ret 0xfffffffffffffff2 x y)

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
