import Kernel.Proofs.PrepQuietReadSites
import Kernel.Proofs.FsRunBadFd

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy (Words Pushed saved)
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x202520
  sp : x.regs[4] = s+56
  stack : Inside Workspace s 64
  fetch : memLoad x.ram (s+56) 64 = ret
  low : ret.toNat < 2^30

def spill (s : Addr) (x : View) : Ram :=
  memStore (saved (s+8) x) s x.regs[0]

structure Entry (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x202535
  sp : y.regs[4] = s
  ax : y.regs[0] = ebadf
  proc : y.regs[7] = x.regs[7]
  fd : y.regs[6] = x.regs[6]
  buf : y.regs[2] = x.regs[2]
  len : y.regs[1] = x.regs[1]
  mem : y.ram = spill s x

structure Returned (s ret v : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+64
  result : y.regs[0] = v
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]

variable {s ret : Addr} {x y : View}

theorem Caller.upper (h : Caller s ret x) : Inside Workspace (s+8) 56 :=
  h.stack.sub 8 56 (by decide)

theorem Caller.words (h : Caller s ret x) : Words (s+8) ret x (spill s x) := by
  have target : memLoad x.ram (s+8+48) 64 = ret := by simpa [BitVec.add_assoc] using h.fetch
  have b := h.stack.1
  have add : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  refine UserCopy.Words.frame (UserCopy.saved_words h.upper target) h.upper ?_
  unfold spill
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem Caller.frame (h : Caller s ret x) :
    Frame (fun p => ¬ Window s.toNat 56 p) x.ram (spill s x) := by
  have b := h.stack.1
  have add : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  unfold spill
  refine Frame.afterWrite _ _ _ ((UserCopy.saved_frame h.upper x).mono ?_) (by omega) ?_
  · intro p hp
    unfold Window at *
    omega
  · intro p hp lo hi
    unfold Window at hp
    omega

theorem enter (h : Caller s ret x) : Cert 9 x (Entry s x) := by
  have sp : x.regs[4] = s+8+48 := by simpa [BitVec.add_assoc] using h.sp
  refine Cert.bind (m := 2) (UserCopy.saveAt saveSites h.pc sp h.upper) ?_
  intro y p
  have pc : y.pc = 0x20252d := p.pc
  have ax := p.regs 0 (by decide) (by decide)
  apply Cert.atPc pc
  slot_step ip20252d with [p.sp,ax,BitVec.add_sub_cancel]
  · simpa [bump] using h.stack.sub 0 8 (by decide)
  slot_step ip20252e with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [ebadf]
  · simpa using p.regs 7 (by decide) (by decide)
  · simpa using p.regs 6 (by decide) (by decide)
  · simpa using p.regs 2 (by decide) (by decide)
  · simpa using p.regs 1 (by decide) (by decide)
  · simp only [p.mem,spill]

theorem finish (h : Caller s ret x) (pc : y.pc = 0x202686) (sp : y.regs[4] = s)
    (words : Words (s+8) ret x y.ram) :
    Cert 8 y (fun z => Returned s ret y.regs[0] x z ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip202686 with [sp]
  refine Cert.weaken (UserCopy.restoreAt popSites rfl ?_ h.upper h.low words) ?_
  · simp
  intro z r
  refine ⟨⟨r.pc,?_,?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15⟩,r.mem⟩
  · simpa [BitVec.add_assoc] using r.sp
  · rw [r.regs 0 (by decide) (by decide)]
    simp

end Kernel.Proofs.Direct.SlotModel.SysRead
