import Kernel.Proofs.FamilyExecPreEnter
import Kernel.Proofs.ProcessRunExecReply
import Kernel.Proofs.FamilyExecPreHandoff

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh AtSchedule AnswerWords OutsideCall
  GuardBytes stateCell state_field raxCell rax_nat answer_write Reply)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

structure AtRefusal (rs : Direct.ProcessRun.Regs) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x201ace
  sp : z.regs[4] = 0x123fea0
  value : z.regs[15] = v
  bxWord : memLoad z.ram 0x123fee8 64 = rs[3]
  r12Word : memLoad z.ram 0x123fef0 64 = rs[12]
  r13Word : memLoad z.ram 0x123fef8 64 = rs[13]
  r14Word : memLoad z.ram 0x123ff00 64 = rs[14]
  r15Word : memLoad z.ram 0x123ff08 64 = rs[15]
  bpWord : memLoad z.ram 0x123ff10 64 = rs[5]
  retWord : memLoad z.ram 0x123ff18 64 = 0x200cae

structure Refused (rs : Direct.ProcessRun.Regs) (m : Ram) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = v
  bx : z.regs[3] = rs[3]
  r12 : z.regs[12] = rs[12]
  r13 : z.regs[13] = rs[13]
  r14 : z.regs[14] = rs[14]
  stride : z.regs[15] = rs[15]
  bp : z.regs[5] = rs[5]
  ram : z.ram = m

theorem refuse {rs : Direct.ProcessRun.Regs} {v : Addr} {z : View} (h : AtRefusal rs v z) :
    SysTransition.History.Safe.Proof 9 z (Refused rs z.ram v) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ace rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad1 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad5 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad6 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad8 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ada rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201adc rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ade rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip201adf rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact h.retWord | simpa [sp] using h.retWord
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals (try simp [sp,h.value])
  all_goals first
    | exact h.bxWord | exact h.r12Word | exact h.r13Word | exact h.r14Word
    | exact h.r15Word | exact h.bpWord

def outsidePre (i : Fin 16) (p : Addr) : Prop :=
  OutsideCall i p ∧ ¬ Window 0x123fee8 48 p ∧ ¬ ExecPreScratch p

theorem guard_outside_pre {p : Addr} (hp : GuardBytes p) (i : Fin 16) : outsidePre i p := by
  refine ⟨(guard_outside_exec hp i).1,(guard_outside_exec hp i).2,?_⟩
  unfold ExecPreScratch
  rcases hp with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
