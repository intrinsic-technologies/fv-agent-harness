import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.PrepQuietReadStack

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

def einval : Addr := 0xffffffffffffffea

structure Caller (t ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x2028c0
  sp : x.regs[4] = t+376
  stack : Inside Workspace t 384
  fetch : memLoad x.ram (t+376) 64 = ret
  low : ret.toNat < 2^30

structure Framed (t : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2028df
  sp : y.regs[4] = t+64
  bp : y.regs[5] = t+368
  r12 : y.regs[12] = einval
  proc : y.regs[7] = x.regs[7]
  fd : y.regs[6] = x.regs[6]
  iov : y.regs[2] = x.regs[2]
  cnt : y.regs[1] = x.regs[1]
  mem : y.ram = memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6]

variable {t ret : Addr} {x y : View}

theorem Caller.upper (h : Caller t ret x) : Inside Workspace (t+328) 56 :=
  h.stack.sub 328 56 (by decide)

theorem above16 (v : Addr) (bound : 17 ≤ v.toNat) :
    condHolds 7 (cmpSpec v 16) = true := by
  have cf : (cmpSpec v 16).CF = false := by
    change decide (v.toNat < 16) = false
    exact decide_eq_false (by omega)
  have zf : (cmpSpec v 16).ZF = false := by
    change (v - 16 == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro sub
    have eq : v = 16 := by simpa using BitVec.sub_eq_iff_eq_add.mp sub
    rw [eq] at bound
    exact absurd bound (by decide)
  rw [condHolds_7,cf,zf]
  rfl

structure Exited (t ret : Addr) (x : View) (v : Addr) (m : Ram) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = t+384
  result : z.regs[0] = v
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  mem : z.ram = m

theorem finish (h : Caller t ret x) (pc : y.pc = 0x20299f) (sp : y.regs[4] = t+64)
    (words : UserCopy.Words (t+328) ret x y.ram) :
    Cert 9 y (Exited t ret x y.regs[12] y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip20299f with []
  slot_step VectorIO.ip2029a2 with [sp,BitVec.add_assoc]
  refine Cert.weaken (UserCopy.restoreAt VectorIO.readvPopSites rfl ?_
    h.upper h.low words) ?_
  · simp
  intro z r
  refine ⟨r.pc,?_,?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.mem⟩
  · simpa [BitVec.add_assoc] using r.sp
  · rw [r.regs 0 (by decide) (by decide)]
    simp

theorem Caller.words (h : Caller t ret x) :
    UserCopy.Words (t+328) ret x (memStore (UserCopy.saved (t+328) x) (t+320) x.regs[6]) := by
  have target : memLoad x.ram (t+328+48) 64 = ret := by simpa [BitVec.add_assoc] using h.fetch
  refine UserCopy.Words.frame (UserCopy.saved_words h.upper target) h.upper ?_
  have b := h.stack.1
  have add : (t+320).toNat = t.toNat + 320 := addr_sum _ 320 (by omega)
  have add' : (t+328).toNat = t.toNat + 328 := addr_sum _ 328 (by omega)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
