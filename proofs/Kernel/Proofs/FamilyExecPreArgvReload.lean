import Kernel.Proofs.FamilyExecPreArgv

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

theorem argvStartR {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View} (h : AtArgv rs m z)
    (some : rs[2] ≠ 0) :
    SysTransition.History.Safe.Proof 5 z
      (fun y => AtLoop rs (memStore (resetArgs m) 0x123fee0 rs[1]) 0 y ∧ y.regs[13] = rs[1]) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019db rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019de rfl sameMx) with [sp,bp]
  · slot_guard [sp,bp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019e2 rfl sameMx)
    0x201ae0 0x2019e8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',h.argv] at hz
    exact some hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019e8 rfl sameMx) with
    [sp,Direct.Form.xor32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019eb rfl sameMx) with
    [sp,Direct.Form.nop]
  all_goals try (first | trivial | (simp [Direct.Form.nop]) | slot_guard [sp])
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [sp,bp,h.bx,h.argv,h.envp,h.ram]

theorem loopCallR {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {z : View}
    (h : AtLoop rs m k z) (envp : z.regs[13] = rs[1]) :
    SysTransition.History.Safe.Proof 5 z (fun x => AtPtrCopy rs m k x ∧ x.regs[13] = rs[1]) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019f0 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019f4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019f9 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019fc rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a00 rfl sameMx) 0x205970
    0x201a05 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    exact stack_ws _ (by decide) (by decide)
  · try simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [sp,bp,h.bx,h.argv,h.index,h.ram,envp]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
