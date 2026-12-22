import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.PrepQuietReadStack
import Kernel.Proofs.FamilyVectorIOEnter

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

structure Caller (t ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x2029c0
  sp : x.regs[4] = t+376
  stack : Inside Workspace t 384
  fetch : memLoad x.ram (t+376) 64 = ret
  low : ret.toNat < 2^30

structure Framed (t : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2029df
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

theorem finish (h : Caller t ret x) (pc : y.pc = 0x202a9f) (sp : y.regs[4] = t+64)
    (words : UserCopy.Words (t+328) ret x y.ram) :
    Cert 9 y (Exited t ret x y.regs[12] y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a9f with []
  slot_step VectorIO.ip202aa2 with [sp,BitVec.add_assoc]
  refine Cert.weaken (UserCopy.restoreAt VectorIO.writevPopSites rfl ?_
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

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
