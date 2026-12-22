import Kernel.Proofs.PagingCall

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {x y z t : View} {k : Nat}

theorem inc_low (h : k < 16) :
    ((bump k).setWidth 32 + 1#32).setWidth 64 = bump (k+1) := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
  change (BitVec.ofNat 32 k + BitVec.ofNat 32 1).setWidth 64 = _
  rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  rfl

theorem branch (k : Nat) (h : k ≤ 16) :
    (if condHolds 5 (cmpSpec ((bump k).setWidth 32) 16#32) then
      0x2089c0#64 else 0x2089ce#64) = next k := by
  have eq : (bump k).setWidth 32 = 16#32 ↔ k = 16 := by
    rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
    constructor
    · intro e
      have a := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at a
      exact a
    · rintro rfl; rfl
  rw [neq_branch]
  unfold next
  by_cases hk : k = 16
  · simp [hk,bump]
  · simp [mt eq.mp hk,hk]

theorem cycle (hk : k < 16) (h : Loop x k y) (c : Called ⟨k,hk⟩ y z)
    (r : SlotInit.Post ⟨k,hk⟩ z t) : Cert 3 t (Loop x (k+1)) := by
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
  apply Cert.atPc r.pc
  paging_cycle [bx,inc_low hk]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,keep.trans ?_,?_,r.source c.input,data,frame⟩
  · exact branch _ hk
  · simp
  · simp [r.sp]
  · simp [bp]
  · paging_keeps
  · obtain ⟨_,fl⟩ := h.flags
    simp only [r.flags,c.flags,fl,Form.overwrite]
    exact ⟨_,rfl⟩

def slotCost := 2 + (SlotInit.cost + 3)

theorem step (hk : k < 16) (h : Loop x k y) : Cert slotCost y (Loop x (k+1)) :=
  (call hk h).bind fun _ c =>
    (SlotInit.run c.input).bind fun _ r => cycle hk h c r

theorem slots (c : Caller x) (h : Started x y) : Cert (slotCost*16) y (Loop x 16) :=
  Cert.iterate (Loop x) (fun lt => step lt) 16 rfl (h.beginLoop c)

end Kernel.Proofs.Direct.Paging
