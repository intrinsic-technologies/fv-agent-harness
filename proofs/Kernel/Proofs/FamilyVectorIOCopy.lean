import Kernel.Proofs.FamilyVectorIOEnter

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {t ret : Addr} {x y : View}

theorem notAbove16 (v : Addr) (small : v.toNat ≤ 16) :
    condHolds 7 (cmpSpec v 16) = false := by
  by_cases lt : v.toNat < 16
  · have cf : (cmpSpec v 16).CF = true := by
      change decide (v.toNat < 16) = true
      exact decide_eq_true lt
    rw [condHolds_7,cf]
    rfl
  · have eq : v = 16 := by
      have n : v.toNat = 16 := by omega
      exact BitVec.eq_of_toNat_eq n
    have zf : (cmpSpec v 16).ZF = true := by
      change (v - 16 == 0) = true
      rw [eq]
      rfl
    rw [condHolds_7,zf]
    simp

structure AtCopy (t : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205970
  sp : y.regs[4] = t+56
  bp : y.regs[5] = t+368
  cnt : y.regs[3] = x.regs[1]
  proc : y.regs[15] = x.regs[7]
  procArg : y.regs[7] = x.regs[7]
  len : y.regs[1] = x.regs[1] <<< 4
  dst : y.regs[6] = t+64
  src : y.regs[2] = x.regs[2]
  r12 : y.regs[12] = einval
  mem : y.ram = memStore (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6]) (t+56) (0x2028ff : Addr)

end Kernel.Proofs.Direct.SlotModel.VectorIO
