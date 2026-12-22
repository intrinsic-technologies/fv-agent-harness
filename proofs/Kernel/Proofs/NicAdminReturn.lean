import Kernel.Proofs.NicAdminRestore
import Kernel.Proofs.NicAdminCheck

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {s ret a : Addr} {x : View} {r : Regs} {h : Nat}

structure Result (s ret : Addr) (r : Regs) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+8
  keep : KeepsRegs [0,1,2,4,6,7,8] r y.regs
  ram : y.ram = x.ram

theorem timeout (hs : Slot s) (low : ret.toNat < 2^30) (pc : x.pc = 0x209f16)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) (keep : Across r x.regs) :
    GuardCert 9 x (fun y => Result s ret r x y ∧ y.regs[0] = 0) := by
  refine (Check.reject pc).bind (m := 8) ?_
  rintro y ⟨out,zero⟩
  have stack : Saved s ret r y.ram := by rw [out.ram]; exact saved
  have across : Across r y.regs := keep.trans (out.regs.mono (by simp))
  have sp' := (out.regs 4 (by decide) (by decide)).trans sp
  refine (restore hs low out.pc sp' stack across).weaken fun z done => ?_
  exact ⟨⟨done.pc,done.sp,done.keep,done.ram.trans out.ram⟩,done.ax.trans zero⟩

theorem finish (hs : Slot s) (low : ret.toNat < 2^30) (pc : x.pc = 0x209eef)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) (keep : Across r x.regs)
    (si : x.regs[6] = a) (buf : Inside Inputs a 64) (bx : x.regs[3].setWidth 32 = 1)
    (tag : x.regs[8].setWidth 32 = BitVec.ofNat 32 h) (hh : h < 13) :
    GuardCert (Check.cost x.ram a h + 8) x
      (fun y => Result s ret r x y ∧ (y.regs[0].setWidth 32 ≠ 0 → Accepted y.ram a h)) := by
  refine (Check.validate pc si buf bx tag hh).bind (m := 8) fun y out => ?_
  have stack : Saved s ret r y.ram := by rw [out.ram]; exact saved
  have across : Across r y.regs := keep.trans (out.regs.mono (by simp))
  have sp' := (out.regs 4 (by decide) (by decide)).trans sp
  refine (restore hs low out.pc sp' stack across).weaken fun z done =>
    ⟨⟨done.pc,done.sp,done.keep,done.ram.trans out.ram⟩,?_⟩
  rw [done.ax,done.ram,out.ram]
  exact out.ok

end Kernel.Proofs.Direct.NicAdmin.Submit
