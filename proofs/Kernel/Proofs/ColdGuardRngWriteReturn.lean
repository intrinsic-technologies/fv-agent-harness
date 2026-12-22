import Kernel.Proofs.ColdGuardRngWriteStack

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Upper (x y : View) : Prop := ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]

structure Returned (x : View) (s result : Addr) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x20283e
  sp : z.regs[4] = s+144
  ax : z.regs[0] = result
  regs : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs z.regs
  ram : z.ram = m

variable {x y z : View} {s result : Addr}

theorem Upper.trans (xy : Upper x y) (yz : Upper y z) : Upper x z :=
  fun j hj lo => (yz j hj lo).trans (xy j hj lo)

theorem Pushed.upper (h : Pushed x s y) : Upper x y :=
  fun j hj lo => h.rest j hj (by simp; omega)

theorem restore (pc : y.pc = 0x20378f) (sp : y.regs[4] = s+16) (st : Stack s)
    (ax : y.regs[0] = result) (w : Words x s y.ram) (upper : Upper x y) :
    Cert 8 y (Returned x s result y.ram) := by
  have area := st.inputs
  apply Cert.atPc pc
  slot_step ip20378f with [sp,BitVec.add_assoc]
  slot_step ip203793 with [BitVec.add_assoc]
  · exact area.sub 88 8 (by decide)
  slot_step ip203794 with [BitVec.add_assoc]
  · exact area.sub 96 8 (by decide)
  slot_step ip203796 with [BitVec.add_assoc]
  · exact area.sub 104 8 (by decide)
  slot_step ip203798 with [BitVec.add_assoc]
  · exact area.sub 112 8 (by decide)
  slot_step ip20379a with [BitVec.add_assoc]
  · exact area.sub 120 8 (by decide)
  slot_step ip20379c with [BitVec.add_assoc]
  · exact area.sub 128 8 (by decide)
  refine Cert.retTo ip20379d 0x20283e (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 136 8 (by decide)
  · simpa [View.sp,View.reg] using w.target
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using ax
  · intro j hj fresh
    simp at fresh
    have cases' : j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ 16 ≤ j := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|lo
    · simpa [View.put] using w.bx
    · simpa [View.put] using w.bp
    · simpa [View.put] using w.r12
    · simpa [View.put] using w.r13
    · simpa [View.put] using w.r14
    · simpa [View.put] using w.r15
    · simpa (disch := omega) [View.put] using upper j hj lo

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
