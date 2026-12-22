import Kernel.Proofs.RoleLoaderExecInodeStackRead
import Kernel.Proofs.RoleLoaderExecInodeRead

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

def enoexec : Addr := 0xfffffffffffffff8#64

def shortMem (s : Addr) (m : Ram) : Ram := memStore (memStore m (s-48) enoexec) (s-64) enoexec

structure ShortExit (s : Addr) (x y z : View) : Prop where
  pc : z.pc = 0x2016fd
  sp : z.regs[4] = s+16
  ax : z.regs[0] = enoexec
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  mem : z.ram = shortMem s y.ram

theorem shortFrame {i : Fin 16} {s src info : Addr} {x : View} (h : Caller i s src info x) (m : Ram) :
    Frame (fun p => ¬ statusWords s p) m (shortMem s m) := by
  have := h.stack
  have := h.dest
  have := h.high
  have l : (s-48).toNat = s.toNat-48 := h.below 48 (by decide)
  have r : (s-64).toNat = s.toNat-64 := h.below 64 (by decide)
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun _ n lo hi => n (.inl ⟨by omega,by omega⟩)
  · exact fun _ n lo hi => n (.inr ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.ProcRecovery.Load

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.ProcRecovery.Load (enoexec shortMem ShortExit shortFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem zero8 (af : Bool) : condHolds 4#4 (testSpec af 0#8 0#8) = true := by
  cases af <;> rfl

theorem ne64 (af : Bool) :
    condHolds 5#4 (testSpec af 0xfffffffffffffff8#64 0xfffffffffffffff8#64) = true := by
  cases af <;> rfl

theorem one3 (af : Bool) : condHolds 5#4 (testSpec af 1#8 3#8) = true := by
  cases af <;> rfl

theorem ProcRecovery.Load.shortExit {i : Fin 16} {s src info : Addr} {x u : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) (pc : u.pc = 0x20644b)
    (sp : u.regs[4] = s-112) (bp : u.regs[5] = s) (ax : u.regs[0] = 0) (bx : u.regs[3] ≠ 0)
    (words : Direct.UserCopy.Words (s-40) 0x2016fd x u.ram) :
    SCert 27 u (ShortExit s x u) := by
  have l : s+0xffffffffffffffd0#64 = s-48 := by bv_omega
  have r : s+0xffffffffffffffc0#64 = s-64 := by bv_omega
  have p72 : s+0xffffffffffffffb8#64 = s-72 := by bv_omega
  have q80 : s+0xffffffffffffffb0#64 = s-80 := by bv_omega
  have low := h.low
  have st := h.stack
  have dst := h.dest
  have hgh := h.high
  have b48 : (s-48).toNat = s.toNat-48 := h.below 48 (by decide)
  have b64 : (s-64).toNat = s.toNat-64 := h.below 64 (by decide)
  have b40 : (s-40).toNat = s.toNat-40 := h.below 40 (by decide)
  have ne : (u.regs[0] == u.regs[3]) = false := by
    rw [ax]; exact beq_eq_false_iff_ne.mpr (Ne.symm bx)
  have top : s-112+0x48#64 = s-40 := by bv_omega
  have w' : Direct.UserCopy.Words (s-40) 0x2016fd x (shortMem s u.ram) :=
    words.frame h.saved ((shortFrame h u.ram).mono fun p hp bad => by
      unfold Direct.ProcRecovery.Load.statusWords Window at bad
      unfold Window at hp
      omega)
  apply SCert.atPc pc
  s_step ProcRecovery.Load.ip20644b with [Direct.Form.cmp64]
  s_jcc32 ProcRecovery.Load.ip20644e to 0x206399 else 0x206454
  refine SCert.atPc (pc := 0x206454) ?_ ?_
  · simp [SlotModel.VectorIO.cmp_z4,ne]
  s_step ProcRecovery.Load.ip206454 with []
  s_store ProcRecovery.Load.ip206456 tame (tame_pc (by decide) mxField_rfl) with [bp,l]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 48 8 (by decide) (by decide)
  · in_stack [bp,l,b48]
  s_jump ProcRecovery.Load.ip20645e to 0x20639e
  s_step ProcRecovery.Load.ip20639e with [Direct.PrepCert.Form.testBytes]
  all_goals try exact True.intro
  refine SCert.atPc (pc := 0x2063a0) ?_ ?_
  · first | rfl | simp
  s_jcc32 ProcRecovery.Load.ip2063a0 to 0x2064d3 else 0x2063a6
  refine SCert.atPc (pc := 0x2064d3) ?_ ?_
  · simp [zero8]
  s_step ProcRecovery.Load.ip2064d3 with []
  s_step ProcRecovery.Load.ip2064d5 with [bp,l,Direct.word64_at]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 48 (by decide)
  s_step ProcRecovery.Load.ip2064d9 with [Direct.Form.test64]
  all_goals try exact True.intro
  s_step ProcRecovery.Load.ip2064dc with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite,ne64]
  s_step ProcRecovery.Load.ip2064df with [bp,r]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 64 (by decide)
  s_step ProcRecovery.Load.ip2064e3 with [ne64]
  s_store ProcRecovery.Load.ip2064e7 tame (tame_pc (by decide) mxField_rfl) with [bp,r]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 64 8 (by decide) (by decide)
  · in_stack [bp,r,b64]
  s_step ProcRecovery.Load.ip2064eb with [bp,p72]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 72 (by decide)
  s_step ProcRecovery.Load.ip2064ef with [bp,q80]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 80 (by decide)
  s_step ProcRecovery.Load.ip2064f3 with [Direct.PrepPci.testAl,KernelObjects.ElfLoader.setWidth8_mergeGPR8,
    setccSpec]
  all_goals try exact True.intro
  refine SCert.atPc (pc := 0x2064f5) ?_ ?_
  · first | rfl | simp
  s_jcc ProcRecovery.Load.ip2064f5 to 0x20650a else 0x2064f7
  refine SCert.atPc (pc := 0x20650a) ?_ ?_
  · simp [one3]
  s_step ProcRecovery.Load.ip20650a with [bp,r,Direct.word64_at]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 64 (by decide)
  s_step ProcRecovery.Load.ip20650e with [sp,top]
  have stack40 : Inside Workspace (s-40) 56 :=
    SlotModel.ProcRecovery.Load.Caller.stackArea h 40 56 (by decide) (by decide)
  refine (UserCopy.restoreAt (s := s-40) (ret := 0x2016fd) (x := x) SlotModel.ProcRecovery.Load.pops rfl ?_
    stack40 (by decide) ?_).weaken ?_
  · simp
    bv_omega
  · simpa [shortMem,enoexec,l,r] using w'
  · intro z ret
    refine ⟨ret.pc,?_,?_,ret.bx,ret.bp,ret.r12,ret.r13,ret.r14,ret.r15,?_⟩
    · rw [ret.sp]; bv_omega
    · rw [ret.regs 0 (by decide) (by decide)]
      simp [enoexec]
    · rw [ret.mem]
      simp [shortMem,enoexec]

end Kernel.Proofs.Direct.SlotModel.StackCopy
