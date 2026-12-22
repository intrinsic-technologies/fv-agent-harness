import Kernel.Proofs.ColdGuardRngWriteReturn
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def noSpace : Addr := 0xffffffffffffffe4

variable {x y z : View} {s : Addr}

theorem testLength (h : Pushed x s y) :
    Cert 2 y (fun z => z.pc = (if x.regs[1] = 0 then 0x20376d else 0x20348e) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  have len := h.rest 1 (by decide) (by decide)
  apply Cert.atPc h.pc
  slot_step ip203485 with [len]
  refine Cert.jcc32 ip203488 0x20376d 0x20348e (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]
  exact .done ⟨rfl,rfl,rfl⟩

theorem empty (pc : y.pc = 0x20376d) (sp : y.regs[4] = s+16) (st : Stack s)
    (w : Words x s y.ram) (upper : Upper x y) :
    Cert 10 y (Returned x s 0 y.ram) := by
  apply Cert.atPc pc
  slot_step ip20376d with []
  refine Cert.jump ip20376f 0x20378f (by decide +kernel) (by decide) rfl ?_
  refine restore rfl ?_ st ?_ w ?_
  · simpa using sp
  · simp
  · intro j hj lo
    simpa (disch := omega) using upper j hj lo

structure Position (x : View) (s : Addr) (z : View) : Prop where
  pc : z.pc = if 0x7fffff < x.regs[6].toNat then 0x20378f else 0x2034a5
  sp : z.regs[4] = s+16
  bp : z.regs[5] = s+128
  ax : z.regs[0] = noSpace
  bx : z.regs[3] = x.regs[6]
  cx : z.regs[1] = x.regs[1]
  di : z.regs[7] = x.regs[7]
  upper : Upper x z
  ram : z.ram = saved s x

theorem testPosition (h : Pushed x s y) (pc : z.pc = 0x20348e)
    (regs : z.regs = y.regs) (mem : z.ram = y.ram) :
    Cert 4 z (Position x s) := by
  have pos := h.rest 6 (by decide) (by decide)
  apply Cert.atPc pc
  slot_step ip20348e with [regs,pos]
  slot_step ip203491 with []
  slot_step ip203498 with []
  refine Cert.jcc32 ip20349f 0x20378f 0x2034a5 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq,pos]
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,?_,mem.trans h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simp [noSpace]
  · simp
  · simpa using h.rest 1 (by decide) (by decide)
  · simpa using h.rest 7 (by decide) (by decide)
  · intro j hj lo
    simpa (disch := omega) using h.upper j hj lo

structure Limited (x : View) (s : Addr) (z : View) : Prop where
  pc : z.pc = if 0x800000 < x.regs[6].toNat + x.regs[1].toNat then 0x20378f else 0x2034b9
  sp : z.regs[4] = s+16
  bp : z.regs[5] = s+128
  ax : z.regs[0] = noSpace
  bx : z.regs[3] = x.regs[6]
  r14 : z.regs[14] = x.regs[1]
  di : z.regs[7] = x.regs[7]
  upper : Upper x z
  ram : z.ram = saved s x

theorem remaining (off len yes no : Addr) (lo : off.toNat ≤ 0x7fffff) :
    (if condHolds 2 (cmpSpec (0x800000 - off) len) then yes else no) =
    if 0x800000 < off.toNat + len.toNat then yes else no := by
  rw [PrepParams.cmp_jb,BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def]
    change _ ≤ 0x800000
    omega)]
  simp only [BitVec.reduceToNat,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem testRoom (h : Position x s y) (lo : x.regs[6].toNat ≤ 0x7fffff) :
    Cert 5 y (Limited x s) := by
  apply Cert.atPc (h.pc.trans (ite_eq_right (Nat.not_lt_of_le lo)))
  slot_step ip2034a5 with [h.cx]
  slot_step ip2034a8 with []
  slot_step ip2034ad with [Direct.UserMap.sub64,h.bx]
  slot_step ip2034b0 with []
  refine Cert.jcc32 ip2034b3 0x20378f 0x2034b9 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨remaining _ _ _ _ lo,?_,?_,?_,?_,?_,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.ax
  · simpa using h.bx
  · simp
  · simpa using h.di
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
