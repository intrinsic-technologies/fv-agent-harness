import Kernel.Proofs.FamilyExecPreSource

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201c12
slot_rule ProcessRun.ExecPre.ip201c15
slot_rule ProcessRun.ExecPre.ip201c18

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

structure ValidateReturned (rs : Direct.ProcessRun.Regs) (z : View) : Prop where
  pc : z.pc = 0x201c12
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]

structure AtCut (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201c1e
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  zero : z.regs[0] = 0
  r15 : z.regs[15] = 0
  ram : z.ram = m

theorem validateOk {rs : Direct.ProcessRun.Regs} {z : View} (h : ValidateReturned rs z)
    (zero : z.regs[0] = 0) :
    SysTransition.History.Safe.Proof 3 z (AtCut rs z.ram) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c12 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c15 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c18 rfl sameMx)
    0x201ace 0x201c1e (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32,zero] at hz
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,zero]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
