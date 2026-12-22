import Kernel.Proofs.ProcRecoveryValidateSites
import Kernel.Proofs.ProcRecoveryTableArgs

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Caller (s ret src info : Addr) (x : View) : Prop where
  pc : x.pc = 0x205f00
  sp : x.regs[4] = s+152
  fetch : memLoad x.ram (s+152) 64 = ret
  di : x.regs[7] = src
  si : x.regs[6] = info
  low : 0x123fe00 ≤ s.toNat
  high : s.toNat ≤ 0x123feb0
  afterSp : s.toNat+160 ≤ info.toNat
  separate : info.toNat+20 ≤ src.toNat
  fits : src.toNat+24 ≤ 0x123fff8
  target : ret.toNat < 2^30

variable {s ret src info : Addr} {x y : View}

theorem Caller.boot (pc : x.pc = 0x205f00) (sp : x.regs[4] = 0x123ff48)
    (fetch : memLoad x.ram 0x123ff48 64 = 0x20160e) (di : x.regs[7] = 0x123ff68)
    (si : x.regs[6] = 0x123ff50) : Caller 0x123feb0 0x20160e 0x123ff68 0x123ff50 x :=
  ⟨pc,sp,fetch,di,si,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem Caller.execve (pc : x.pc = 0x205f00) (sp : x.regs[4] = 0x123fe98)
    (fetch : memLoad x.ram 0x123fe98 64 = 0x201c12) (di : x.regs[7] = 0x123fec0)
    (si : x.regs[6] = 0x123fea8) : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x :=
  ⟨pc,sp,fetch,di,si,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem Caller.saved (h : Caller s ret src info x) : Inside Workspace (s+104) 56 := by
  have := h.low
  have := h.high
  exact Inside.plus (a := s) (k := 104) (by omega) (by omega)
    fun _ l u => .inr (.inl ⟨by omega,by omega⟩)

theorem Caller.descriptor (h : Caller s ret src info x) : Table.Descriptor s src :=
  ⟨by have := h.afterSp; have := h.separate; omega,h.fits⟩

theorem Caller.input (h : Caller s ret src info x) : Inside Inputs src 24 := by
  have := h.low
  have := h.descriptor.afterSp
  have := h.fits
  exact ⟨by omega,by omega,fun _ l u => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩

theorem Caller.localArea (h : Caller s ret src info x) : Inside Workspace s 160 := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

def initial (s : Addr) (x : View) := UserCopy.saved (s+104) x

theorem Caller.savedFrame (h : Caller s ret src info x) :
    Frame (fun p => ¬ Window (s.toNat+104) 48 p) x.ram (initial s x) := by
  have e : (s+104).toNat = s.toNat+104 := addr_sum s 104 (by have := h.high; omega)
  have frame := UserCopy.saved_frame h.saved x
  rw [e] at frame
  exact frame

theorem Caller.descriptorFrame (h : Caller s ret src info x) :
    Frame (Window src.toNat 24) x.ram (initial s x) := by
  have := h.afterSp
  have := h.separate
  apply h.savedFrame.mono
  intro p a b
  unfold Window at a b
  omega

theorem Caller.words (h : Caller s ret src info x) : UserCopy.Words (s+104) ret x (initial s x) :=
  UserCopy.saved_words h.saved (by simpa [BitVec.add_assoc] using h.fetch)

theorem save (h : Caller s ret src info x) :
    Cert 7 x (UserCopy.Pushed 0x205f00 (s+104) x) :=
  UserCopy.saveAt pushes h.pc (by simpa [BitVec.add_assoc] using h.sp) h.saved

structure Released (s : Addr) (y z : View) : Prop where
  pc : z.pc = 0x20619f
  sp : z.regs[4] = s+104
  ax : z.regs[0] = y.regs[3]
  mem : z.ram = y.ram

theorem release (pc : y.pc = 0x206198) (sp : y.regs[4] = s+32) :
    Cert 2 y (Released s y) := by
  apply Cert.atPc pc
  direct_step ip206198
  direct_step ip20619b
  apply Cert.done
  refine ⟨rfl,?_,by simp,rfl⟩
  simp [sp,Form.add_value,BitVec.add_assoc]

structure Returned (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+160
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  ax : z.regs[0] = y.regs[3]
  mem : z.ram = y.ram

theorem leave (h : Caller s ret src info x) (pc : y.pc = 0x206198)
    (sp : y.regs[4] = s+32) (words : UserCopy.Words (s+104) ret x y.ram) :
    Cert 9 y (Returned s ret x y) := by
  refine (release pc sp).bind (m := 7) fun a q => ?_
  have w : UserCopy.Words (s+104) ret x a.ram := q.mem.symm ▸ words
  refine (UserCopy.restoreAt pops q.pc q.sp h.saved h.target w).weaken fun z r =>
    ⟨r.pc,?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,?_,r.mem.trans q.mem⟩
  · simpa [BitVec.add_assoc] using r.sp
  · exact (r.regs 0 (by decide) (by decide)).trans q.ax

end Kernel.Proofs.Direct.ProcRecovery.Validate
