import Kernel.Proofs.FamilyExecPreEnter
import Kernel.Proofs.FamilyExecPreResolveSites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip205010
slot_rule ProcessRun.ExecPre.ip205011
slot_rule ProcessRun.ExecPre.ip205014
slot_rule ProcessRun.ExecPre.ip205016
slot_rule ProcessRun.ExecPre.ip205017
slot_rule ProcessRun.ExecPre.ip20501b
slot_rule ProcessRun.ExecPre.ip20501e
slot_rule ProcessRun.ExecPre.ip205021
slot_rule ProcessRun.ExecPre.ip205025
slot_rule ProcessRun.ExecPre.ip205029
slot_rule ProcessRun.ExecPre.ip20502e
slot_rule ProcessRun.ExecPre.ip205034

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

def resolveFrame (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (execStack rs m) 0x123fe98 (0x2019b0 : Addr))
    0x123fe90 (0x123ff10 : Addr)) 0x123fe88 rs[14]) 0x123fe80 rs[7]) 0x123fe68 (0x205039 : Addr)

structure AtResolveUser (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123fe68
  bp : y.regs[5] = 0x123fe90
  proc : y.regs[7] = rs[7]
  path : y.regs[6] = rs[6]
  buf : y.regs[2] = 0x629300
  dir : y.regs[1] = 0x123fe78
  ino : y.regs[8] = 0x123fe7c
  name : y.regs[9] = 0x629400
  out : y.regs[3] = 0x123fedc
  caller : y.regs[14] = rs[7]
  argv : y.regs[12] = rs[2]
  envp : y.regs[13] = rs[1]
  r15 : y.regs[15] = rs[15]
  ram : y.ram = resolveFrame rs m

theorem toResolveUser {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View}
    (h : AtResolveExec rs m z) :
    SysTransition.History.Safe.Proof 12 z (AtResolveUser rs m) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205010 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205011 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205014 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205016 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205017 rfl sameMx) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20501b rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20501e rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205021 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205025 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205029 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20502e rfl sameMx) with
    [sp,Direct.Form.imm32X,Direct.Form.assign]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205034 rfl sameMx) 0x203f10
    0x205039 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    exact stack_ws _ (by decide) (by decide)
  · try simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,h.bp,h.proc,h.path,h.ino,h.bx,h.argv,h.envp,h.r14,h.r15,h.ram,resolveFrame]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
