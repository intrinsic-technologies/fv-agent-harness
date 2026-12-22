import Kernel.Proofs.NanoTimeAccess
import Kernel.Proofs.NanoTimeSlot

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {s ret tick : Addr} {x y z t : View} {m : Ram}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b c : PlatformState} {J : Addr → UInt8 → Prop}

structure Copied (u : Fin 16) (s : Addr) (x z y : View) : Prop extends
    Direct.UserCopy.Bulk.Post (c6iMetalLayout.slotRange u).contains (s-72) 0x206e46 0 z y where
  bytes : ∀ k, k < 16 → ∃ p, userByteAddress z.ram u ((destination x).toNat+k) true p ∧
    peek y.ram p = peek z.ram (s+16+bump k)

structure Delivered (u : Fin 16) (s ret : Addr) (x : View) (tick : Addr) (t : View) : Prop where
  exit : Exit ret 0 x t
  frame : Frame (intact s) x.ram t.ram
  others : ∀ v, v ≠ u → Frame (c6iMetalLayout.slotRange v).contains x.ram t.ram
  written : Written u x tick t.ram

theorem Request.deliver (r : Request u s ret x tick z) (low : ret.toNat < 2^30)
    (h : Copied u s x z y) : Cert 6 y (Delivered u s ret x tick) := by
  have fr : Frame (copyFrame s u) z.ram y.ram := by
    have result := h.frame
    unfold Direct.UserCopy.Bulk.scratch at result
    rw [scratch_addr] at result
    exact result
  obtain ⟨words,r12,r13⟩ := r.restore
  have saved := words.frame r.stack (r.stack.afterCopy (i := u) fr)
  apply (SlotModel.NanoTime.Sys.restore r.stack low h.pc (h.sp.trans (return_addr s))
    (h.r12.trans r12) (h.r13.trans r13) saved).weaken
  intro a done
  refine ⟨⟨done.pc,?_,done.ax.trans h.result,done.bx,done.bp,done.r12,done.r13,
    done.r14,done.r15⟩,?_,?_,?_⟩
  · rw [done.sp,r.top,BitVec.add_assoc]; rfl
  · rw [done.ram]
    have := r.stack.lo
    have := r.stack.minus88
    refine (r.frame.mono ?_).trans ((copyFrame.input fr).mono ?_)
    all_goals
      rintro p ⟨inp,hp⟩
      exact ⟨inp,by unfold Window at *; omega⟩
  · intro v ne
    rw [done.ram]
    exact (r.slots v).trans (copyFrame.other r.stack fr v ne)
  · rw [done.ram]
    exact r.written fr h.bytes

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
