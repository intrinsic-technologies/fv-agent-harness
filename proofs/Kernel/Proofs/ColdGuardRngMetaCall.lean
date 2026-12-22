import Kernel.Proofs.PrepMapSafe

namespace Kernel.Proofs.Direct.PrepMap.Meta
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {l : Loader} {x y : View} {m n : Ram}
variable {pc a b ret : Addr} {r t : PhysRange}

def Earlier (a p : Addr) : Prop := 0x123ff30 ≤ p.toNat ∧ p.toNat < a.toNat

theorem preserve (slot : Slot a) (frame : Frame (Earlier a) m n)
    (old : Stored m b t) (lo : 0x123ff30 ≤ b.toNat) (hi : b.toNat + 8 ≤ a.toNat) :
    Stored n b t := by
  have bound := slot.2
  have off : (b+4).toNat = b.toNat + 4 := by
    simp only [BitVec.toNat_add,BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · refine Eq.trans (frame.load ?_) old.lo
    refine ⟨by omega,by omega,?_⟩
    intro p left right
    unfold Earlier
    omega
  · refine Eq.trans (frame.load ?_) old.hi
    refine ⟨by omega,by omega,?_⟩
    intro p left right
    unfold Earlier
    omega

structure Called (x : View) (a : Addr) (r : PhysRange) (ret : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fef0
  ax : y.regs[0] = 1
  keep : KeepsRegs [0,1,4,6] x.regs y.regs
  stack : Stack y.ram
  frame : Frame OutsideStack x.ram y.ram
  earlier : Frame (Earlier a) x.ram y.ram
  stored : Stored y.ram a r

def callee (x : View) (ret : Addr) : View :=
  ⟨0x20ae70,x.put 4 0x123fee8,x.flags,memStore x.ram 0x123fee8 ret⟩

theorem called (slot : Slot a) (stack : Stack x.ram)
    (h : SafeReturn (callee x ret) a r ret y) : Called x a r ret y := by
  refine ⟨h.pc,h.sp,h.ax,?_,?_,?_,?_,h.stored slot⟩
  · intro j hj fresh
    rw [h.keep j hj fresh]
    have ne : 4 ≠ j := by simp at fresh; omega
    change (Vector.set x.regs 4 (0x123fee8 : Addr))[j] = x.regs[j]
    simp [ne]
  · rw [h.mem]
    exact (stack.store _ ret).save _ _ _
  · rw [h.mem]
    refine Frame.trans ?_ (saveSpan_outside slot _ _ _)
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    unfold OutsideStack Window at hp
    change 0x123fee8 ≤ p.toNat at lo
    change p.toNat < 0x123fef0 at hi
    omega
  · rw [h.mem]
    refine Frame.trans ?_ ((saveSpan_frame slot _ _ _).mono ?_)
    · refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
      intro p hp lo hi
      change p.toNat < 0x123fef0 at hi
      exact (Nat.not_lt_of_le (Nat.le_trans (by decide) hp.1)) hi
    · intro p hp
      unfold Earlier at hp
      unfold Untouched Window
      omega

def callCost (r : PhysRange) := 16 + (Safe.cost r + 2) + 1

theorem call {d : BitVec 32} (site : PrepCert.Site pc (PrepCert.Form.call d))
    (target : pc+5+d.signExtend 64 = 0x20ae70) (fall : pc+5 = ret) (text : inText ret)
    (safe : SafeSpan r) (pos : 0 < r.size) (slot : Slot a) (stack : Stack x.ram)
    (ip : x.pc = pc) (sp : x.regs[4] = 0x123fef0)
    (dx : x.regs[2] = a) (di : x.regs[7] = r.base) (si : x.regs[6] = bump r.size) :
    PrepCert.Cert w l (callCost r) x (Called x a r ret) := by
  have rsp : x.sp-8 = 0x123fee8 := by change x.regs[4]-8 = _; rw [sp]; rfl
  refine PrepCert.Cert.call site 0x20ae70 ret target fall (by unfold inText; decide) ip ?_ ?_ ?_
  · rw [rsp]
    exact stack.slot (by decide) (by decide)
  · rw [rsp]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  · rw [rsp]
    refine (safe_span_cost w l (x := callee x ret) safe pos slot (stack.store _ ret)
      text (word64_at _ _ _) rfl ?_ ?_ ?_ ?_).weaken fun _ h => called slot stack h
    · prep_regs [callee]
    · prep_regs [callee,dx]
    · prep_regs [callee,di]
    · prep_regs [callee,si]

end Kernel.Proofs.Direct.PrepMap.Meta
