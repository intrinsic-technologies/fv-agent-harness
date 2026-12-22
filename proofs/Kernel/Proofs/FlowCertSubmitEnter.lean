import Kernel.Proofs.FlowCertSubmitEnterSites
import Kernel.Proofs.FlowCertSubmitFrame
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

structure SubmitPushed (x y : View) : Prop where
  pc : y.pc = 0x209f37
  sp : y.regs[4] = 0x123fe70
  bp : y.regs[5] = 0x123fe80
  regs : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = submitPush x

structure SubmitEntry (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = 0x123fde8
  bp : y.regs[5] = 0x123fe80
  bx : y.regs[3] = 0x123fed8
  r14 : y.regs[14] = 0x123ff60
  rdi : y.regs[7] = 0x123ff60
  rsi : y.regs[6] = 0x123fed8
  dx : y.regs[2] = 0xb2d05e00
  cx : y.regs[1] = 0x17d78400
  regs : KeepsRegs [1,2,3,4,5,14] x.regs y.regs
  ram : y.ram = submitStack x

variable {x y : View}

theorem submitPrologue (pc : x.pc = 0x209f30) (sp : x.regs[4] = 0x123fe88) :
    GuardCert 4 x (SubmitPushed x) := by
  apply GuardCert.atPc pc
  guard_step ip209f30 with [sp]
  · direct_guard [sp]
  guard_step ip209f31 with [sp]
  guard_step ip209f34 with [sp]
  · direct_guard [sp]
  guard_step ip209f36 with [sp]
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem submitArgs (pre : SubmitPushed x y) (di : x.regs[7] = 0x123ff60)
    (si : x.regs[6] = 0x123fed8) : GuardCert 6 y (SubmitEntry x) := by
  have sp := pre.sp
  have dst := (pre.regs 6 (by decide) (by decide)).trans si
  have src := (pre.regs 7 (by decide) (by decide)).trans di
  apply GuardCert.atPc pre.pc
  guard_step ip209f37 with [sp,Form.imm81,Form.immGroup,Form.ImmMode.word,
    Form.ImmMode.width,Form.ImmMode.code,Form.ImmMode.rm,Form.sub_value]
  guard_step ip209f3e with [sp,dst]
  guard_step ip209f41 with [sp,src]
  guard_step ip209f44 with [sp]
  guard_step ip209f49 with [sp]
  refine GuardCert.call ip209f4e 0x209d70 0x209f53 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [pre.bp]
  · simp
  · simp
  · simp [src]
  · simp [dst]
  · simp
  · simp
  · intro j hj ne
    simp at ne
    obtain ⟨n1,n2,n3,n4,n5,n14⟩ := ne
    simp [Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n14]
    exact pre.regs j hj (by simp [n4,n5])
  · rw [pre.ram]
    rfl

theorem submitEnter (pc : x.pc = 0x209f30) (sp : x.regs[4] = 0x123fe88)
    (di : x.regs[7] = 0x123ff60) (si : x.regs[6] = 0x123fed8) :
    GuardCert 10 x (SubmitEntry x) :=
  (submitPrologue pc sp).bind (m := 6) fun _ pre => submitArgs pre di si

theorem SubmitEntry.saved {ret : Addr} (h : SubmitEntry x y) (outer : WordAt x.ram 0x123fe88 ret) :
    SubmitSaved x.regs ret y.ram := by rw [h.ram]; exact submitSaved outer

theorem SubmitEntry.ret (h : SubmitEntry x y) : WordAt y.ram 0x123fde8 0x209f53 := by
  rw [h.ram]
  exact submitReturn x

theorem SubmitEntry.frame (h : SubmitEntry x y) : Frame submitOutside x.ram y.ram := by
  rw [h.ram]
  exact submitFrame x

end Kernel.Proofs.Direct.FlowCert
