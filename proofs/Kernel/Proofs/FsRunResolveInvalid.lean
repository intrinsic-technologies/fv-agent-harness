import Kernel.Proofs.FsRunResolveParsed
import Kernel.Proofs.FsRunResolveExitSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def scratchSafe (x : View) (s p : Addr) : Prop :=
  OutsideCopy x s p ∧ ¬ Window x.regs[9].toNat 61 p

structure Back (x : View) (s ret v : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+192
  ax : z.regs[0] = v
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]

variable {x y z : View} {s ret v : Addr} {cur : BitVec 32} {k n : Nat}

theorem exit_branch (pc : y.pc = 0x203f8d) (flag : y.regs[10] = 1) :
    Cert 3 y (fun z => z.pc = 0x20423f ∧ z.regs[4] = y.regs[4] ∧
      z.regs[0] = y.regs[0] ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip203f8d with []
  slot_step ip203f90 with [Direct.PrepMap.test32X,flag]
  refine Cert.jcc32 ip203f93 0x20423f 0x203f99 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,by simp,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem exit_back (pc : y.pc = 0x203f8d) (flag : y.regs[10] = 1) (code : y.regs[0] = v)
    (sp : y.regs[4] = s+80) (st : Stack s) (low : ret.toNat < 2^30)
    (words : Words x s ret y.ram) :
    Cert 11 y (fun z => Back x s ret v z ∧ z.ram = y.ram) := by
  refine (exit_branch pc flag).bind (m := 8) ?_
  rintro u ⟨ip,rsp,ax,ram⟩
  have w : Words x s ret u.ram := by rw [ram]; exact words
  refine (restore ip (rsp.trans sp) st low w).weaken fun _ r => ?_
  exact ⟨⟨r.pc,r.sp,r.ax.trans (ax.trans code),r.bx,r.bp,r.r12,r.r13,r.r14,r.r15⟩,
    r.ram.trans ram⟩

theorem invalid (pc : y.pc = 0x203f80) (sp : y.regs[4] = s+80)
    (st : Stack s) (low : ret.toNat < 2^30) (words : Words x s ret y.ram) :
    Cert 13 y (fun z => Back x s ret 0xffffffffffffffea z ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip203f80 with []
  slot_step ip203f87 with []
  exact exit_back rfl (by simp) (by simp) (by simpa using sp) st low words

theorem reject_long (pc : y.pc = 0x203fe2) (h : Cursor x s cur k y)
    (buf : Buffer x.regs[2]) (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61)
    (c : Component y.ram x.regs[2] k n) (long : 60 < n)
    (st : Stack s) (low : ret.toNat < 2^30) (words : Words x s ret y.ram)
    (fr : Frame (scratchSafe x s) x.ram y.ram) :
    Cert (4+12*60+7+13) y (fun z => Back x s ret 0xffffffffffffffea z ∧
      Frame (scratchSafe x s) x.ram z.ram) := by
  refine (overlong pc h buf name sep c long).bind (m := 13) ?_
  rintro t ⟨ip,sp,ram⟩
  have kept : Frame (fun p => ¬ Window x.regs[9].toNat 61 p) y.ram t.ram := by
    rw [ram]
    exact assemble_frame _ _ _ name (Nat.le_refl 60)
  have saved := words.frame st (kept.mono (by
    intro p hp
    have hi := name.2
    have lo := st.lo
    unfold Window at hp ⊢
    omega))
  refine (invalid ip sp st low saved).weaken ?_
  rintro z ⟨back,eq⟩
  exact ⟨back,by rw [eq]; exact fr.trans (kept.mono fun _ hp => hp.2)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
