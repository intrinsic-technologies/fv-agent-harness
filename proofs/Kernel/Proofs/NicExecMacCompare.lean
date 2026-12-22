import Kernel.Proofs.NicExecMacLoop
import Kernel.Proofs.NicExecAttributes

namespace Kernel.Proofs.Direct.NicExec.MacCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View}

theorem start (h : Attributes.CompareCall x y) : GuardCert 6 y (Loop x 0) := by
  apply GuardCert.atPc h.pc
  guard_step ip206f10 with [h.sp,h.bp]
  · direct_guard []
  guard_step ip206f11 with []
  guard_step ip206f14 with [h.len]
  refine GuardCert.jcc ip206f17 0x206f36 0x206f19 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  guard_flow_206f19 []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [bump]
  · simp [h.len]
  · simp
  · simp [h.src]
  · simp [h.mac]
  · intro j hj free
    have n1 : 1 ≠ j := fun e => free (by simp [e])
    have n4 : 4 ≠ j := fun e => free (by simp [e])
    have n5 : 5 ≠ j := fun e => free (by simp [e])
    simp [n1,n4,n5]
    exact h.keep j hj (by simp at free ⊢; omega)
  · rw [h.mem]
    rfl

structure Returned (pc : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  ax : y.regs[0] = 0
  sp : y.regs[4] = 0x123fe90
  bp : y.regs[5] = 0x123ffd0
  keep : KeepsRegs [0,1,2,4,5,6,7,8] x.regs y.regs
  mem : y.ram = stack x.ram

theorem finish (h : Loop x 6 y) : GuardCert 3 y (Returned 0x208ecc x) := by
  have bp : memLoad y.ram 0x123fe80 64 = 0x123ffd0 := by
    rw [h.mem]
    direct_readback [stack]
  have ret : memLoad y.ram 0x123fe88 64 = 0x208ecc := by
    rw [h.mem]
    direct_readback [stack]
  have pc : y.pc = 0x206f36 := h.pc
  apply GuardCert.atPc pc
  guard_flow_206f36 [h.sp]
  refine GuardCert.retTo ip206f39 0x208ecc (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact ret
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,h.mem⟩
  · simp
  · simp
  · simp
    exact bp
  · intro j hj free
    have n0 : 0 ≠ j := fun e => free (by simp [e])
    have n4 : 4 ≠ j := fun e => free (by simp [e])
    have n5 : 5 ≠ j := fun e => free (by simp [e])
    simp [n0,n4,n5]
    exact h.keep j hj free

theorem run (ip : x.pc = 0x208eb6) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) (eq : Equal x.ram) :
    GuardCert 57 x (Returned 0x208f24 x) := by
  refine (Attributes.compareCall ip sp bp).bind (m := 53) ?_
  intro y call
  refine (start call).bind (m := 47) ?_
  intro z init
  have body : GuardCert (7*6) z (Loop x 6) :=
    GuardCert.iterate (Loop x) (fun lt s => s.cycle lt eq) 6 rfl init
  refine body.bind (m := 5) ?_
  intro a last
  refine (finish last).bind (m := 2) ?_
  intro b out
  apply (Queue.matchResult out.ip).weaken
  intro c result
  rw [Queue.resultPC,out.ax,ite_eq_left (by decide)] at result
  refine ⟨result.pc,?_,?_,?_,?_,result.ram.trans out.mem⟩
  · rw [result.regs,out.ax]
  · rw [result.regs,out.sp]
  · rw [result.regs,out.bp]
  · rw [result.regs]
    exact out.keep

end Kernel.Proofs.Direct.NicExec.MacCompare
