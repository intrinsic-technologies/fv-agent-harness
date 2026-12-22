import Kernel.Proofs.FamilyExecPreResolveCall

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip205039
slot_rule ProcessRun.ExecPre.ip20503c
slot_rule ProcessRun.ExecPre.ip20503e
slot_rule ProcessRun.ExecPre.ip205042
slot_rule ProcessRun.ExecPre.ip205043
slot_rule ProcessRun.ExecPre.ip205045
slot_rule ProcessRun.ExecPre.ip205046

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem test_z (f : Bool) (v : Addr) : condHolds 4#4 (testSpec f v v) = (v == 0) :=
  Form.test_equal _ _

theorem test_z' (f : Bool) (v : Addr) : condHolds 4 (testSpec f v v) = (v == 0) :=
  Form.test_equal _ _

structure ResolveReturned (rs : Direct.ProcessRun.Regs) (y : View) : Prop where
  pc : y.pc = 0x205039
  sp : y.regs[4] = 0x123fe70
  bp : y.regs[5] = 0x123fe90
  out : y.regs[3] = 0x123fedc
  caller : y.regs[14] = rs[7]
  argv : y.regs[12] = rs[2]
  envp : y.regs[13] = rs[1]
  r15 : y.regs[15] = rs[15]
  bxWord : memLoad y.ram 0x123fe80 64 = rs[7]
  r14Word : memLoad y.ram 0x123fe88 64 = rs[14]
  bpWord : memLoad y.ram 0x123fe90 64 = 0x123ff10
  retWord : memLoad y.ram 0x123fe98 64 = 0x2019b0

structure ResolveFailed (rs : Direct.ProcessRun.Regs) (m : Ram) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x2019b0
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  value : z.regs[0] = v
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  envp : z.regs[13] = rs[1]
  r14 : z.regs[14] = rs[14]
  r15 : z.regs[15] = rs[15]
  ram : z.ram = m

theorem resolveFailed {rs : Direct.ProcessRun.Regs} {y : View} (h : ResolveReturned rs y)
    (nz : y.regs[0] ≠ 0) :
    SysTransition.History.Safe.Proof 7 y (ResolveFailed rs y.ram y.regs[0]) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205039 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20503c rfl sameMx) 0x205047
    0x20503e (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store,test_z,test_z',beq_iff_eq] at hz
    exact nz hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20503e rfl sameMx) with
    [sp,Direct.Form.add8]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205042 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205043 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205045 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205046 rfl sameMx)
    0x2019b0 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact h.retWord | simpa [sp] using h.retWord
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (try simp [sp,h.bp,h.argv,h.envp,h.r15])
  all_goals first | exact h.bxWord | exact h.r14Word | exact h.bpWord | exact h.retWord

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
