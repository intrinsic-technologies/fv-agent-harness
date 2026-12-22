import Kernel.Proofs.UserCopyRunComplete
import Kernel.Proofs.UserCopyRunProgress

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

variable {i : Fin 16} {wr : Bool} {va len q s ret : Addr} {x y : View}

theorem Result.success (h : Result wr i va q len s ret x y)
    (good : Access.result x.ram wr i va len = 0) (stack : Space s)
    (present : UserRun.SlotBacked x.ram i) : Success wr i va q len s ret x y :=
  ⟨⟨h.pc,h.sp,h.result.trans good,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,h.frame⟩,
    h.bytes (h.result.trans good),h.backed stack present,h.keep⟩

theorem Result.refused (h : Result wr i va q len s ret x y)
    (bad : Access.result x.ram wr i va len ≠ 0) :
    Post (fun _ => False) s ret Leaf.fault x y := by
  have v : y.regs[0] = Leaf.fault := h.result.trans ((Access.result_cases _ _ _ _ _).resolve_left bad)
  have fr := h.unchanged (.inr (by rw [v]; decide))
  exact ⟨h.pc,h.sp,v,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,fr.mono fun _ p => p.1⟩

end Kernel.Proofs.Direct.UserCopy.Bulk
