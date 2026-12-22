import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.PagingCycle

namespace Kernel.Proofs.Direct.ColdGuard.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.Paging NicExec
open SlotInit (shr_z)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {x y z t : View} {k : Nat}

theorem leaves (h : Base x y) : GuardCert 15 y (Leaves x) := by
  apply GuardCert.atPc h.pc
  guard_step ip208915 with [h.r1]
  guard_step ip20891c with [h.r9]
  guard_step ip20891f with [h.r9]
  guard_step ip208923 with [h.r1,h.r7]
  guard_step ip20892b with [h.r9,shr_z]
  guard_step ip20892f with []
  guard_step ip208939 with [Form.store64]
  · direct_guard []
  guard_step ip20893c with []
  guard_step ip208943 with [Form.store64]
  · direct_guard []
  guard_step ip208947 with []
  guard_step ip20894a with []
  guard_step ip20894e with [h.r1,h.r7]
  guard_step ip208956 with [shr_z]
  guard_step ip20895a with []
  guard_step ip208961 with [Form.store64]
  · direct_guard []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.keep.trans ?_,?_,?_⟩
  all_goals try first | (paging_keeps; done) | (simp [h.r0,h.r1,h.r2,h.sp,h.bp,h.r6,h.r7,h.r9]; done)
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [h.ram]
    rfl

theorem pointers (h : Leaves x y) : GuardCert 18 y (Started x) := by
  apply GuardCert.atPc h.pc
  guard_step ip208964 with [h.r9]
  guard_step ip208968 with [h.r6]
  guard_step ip20896b with [h.r6]
  guard_step ip20896f with [h.r1,h.r7]
  guard_step ip208977 with [h.r6,shr_z]
  guard_step ip20897b with [Form.store64]
  · direct_guard []
  guard_step ip208982 with [h.r8]
  guard_step ip208986 with [h.r2]
  guard_step ip208989 with [h.r2]
  guard_step ip20898d with [h.r1,h.r7]
  guard_step ip208995 with [h.r2,shr_z]
  guard_step ip208999 with [Form.store64]
  · direct_guard []
  guard_step ip2089a0 with [h.r6]
  guard_step ip2089a4 with [Form.store64,h.r0]
  · direct_guard []
  guard_step ip2089a8 with [h.r2]
  guard_step ip2089ac with [Form.store64,h.r0]
  · direct_guard []
  guard_step ip2089b0 with []
  guard_step ip2089b2 with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,h.keep.trans ?_,?_,?_⟩
  · simp
  · simp [h.sp]
  · simp [h.bp]
  · paging_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [h.ram]
    rfl

theorem call (hk : k < 16) (h : Loop x k y) : GuardCert 2 y (Called ⟨k,hk⟩ y) := by
  have pc : y.pc = 0x2089c0 := h.pc.trans (by simp [next,Nat.ne_of_lt hk])
  have mov := SlotInit.move_low (k := k) (by omega)
  apply GuardCert.atPc pc
  guard_step ip2089c0 with [h.bx,mov]
  refine GuardCert.call ip2089c2 0x2050c0 0x2089c7 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [h.sp]
  · simp [h.sp]
  apply GuardCert.done
  simp only [h.sp]
  refine ⟨⟨rfl,?_,?_,h.src.frame ?_,word64_at _ _ _⟩,?_,rfl,rfl⟩
  · simp
  · simp
  · unfold SlotInit.stable
    direct_frame []
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem cycle (hk : k < 16) (h : Loop x k y) (c : Called ⟨k,hk⟩ y z)
    (r : SlotInit.Post ⟨k,hk⟩ z t) : GuardCert 3 t (Loop x (k+1)) := by
  have bx : t.regs[3] = bump k :=
    r.bx.trans ((c.regs 3 (by decide) (by decide)).trans h.bx)
  have bp : t.regs[5] = 0x123ffd0 :=
    r.bp.trans ((c.regs 5 (by decide) (by decide)).trans h.bp)
  have keep : upper x.regs t.regs := by
    intro j hj lo
    have old := (c.regs j hj (by simp; omega)).trans (h.keep j hj lo)
    by_cases eq : j = 14
    · subst j; exact r.r14.trans old
    exact (r.keep j hj lo eq).trans old
  obtain ⟨data,frame⟩ := update hk h c r
  apply GuardCert.atPc r.pc
  guard_step ip2089c7 with [bx,inc_low hk]
  guard_step ip2089c9 with [bx,inc_low hk]
  refine GuardCert.jcc ip2089cc 0x2089c0 0x2089ce (by decide +kernel)
    (by decide) (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,keep.trans ?_,?_,r.source c.input,data,frame⟩
  · exact branch _ hk
  · simp
  · simp [r.sp]
  · simp [bp]
  · paging_keeps
  · obtain ⟨_,fl⟩ := h.flags
    simp only [r.flags,c.flags,fl,Form.overwrite]
    exact ⟨_,rfl⟩

end Kernel.Proofs.Direct.ColdGuard.Paging
