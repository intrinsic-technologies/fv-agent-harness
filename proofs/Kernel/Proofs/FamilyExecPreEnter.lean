import Kernel.Proofs.FamilyExecPreSites
import Kernel.Proofs.ProcessRunExecDenied
import Kernel.Proofs.SlotModelHistoryRule

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip20199e
slot_rule ProcessRun.ExecPre.ip2019a1
slot_rule ProcessRun.ExecPre.ip2019a4
slot_rule ProcessRun.ExecPre.ip2019a7
slot_rule ProcessRun.ExecPre.ip2019ab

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

theorem stack_ws (a : Addr) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Inside Workspace a 8 :=
  ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

structure AtResolveExec (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x205010
  sp : y.regs[4] = 0x123fe98
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = rs[7]
  path : y.regs[6] = rs[6]
  ino : y.regs[2] = 0x123fedc
  bx : y.regs[3] = rs[7]
  argv : y.regs[12] = rs[2]
  envp : y.regs[13] = rs[1]
  r14 : y.regs[14] = rs[14]
  r15 : y.regs[15] = rs[15]
  ram : y.ram = memStore (execStack rs m) 0x123fe98 (0x2019b0 : Addr)

theorem toResolveExec {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View}
    (pc : z.pc = 0x20199e) (h : ExecSetup rs m z) :
    SysTransition.History.Safe.Proof 5 z (AtResolveExec rs m) := by
  have sp := h.sp
  have bp := h.bp
  have k1 : z.regs[1] = rs[1] := h.keep 1 (by decide) (by decide)
  have k2 : z.regs[2] = rs[2] := h.keep 2 (by decide) (by decide)
  have k6 : z.regs[6] = rs[6] := h.keep 6 (by decide) (by decide)
  have k7 : z.regs[7] = rs[7] := h.keep 7 (by decide) (by decide)
  have k14 : z.regs[14] = rs[14] := h.keep 14 (by decide) (by decide)
  have k15 : z.regs[15] = rs[15] := h.keep 15 (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20199e rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019a1 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019a4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019a7 rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019ab rfl sameMx) 0x205010
    0x2019b0 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]
    exact stack_ws _ (by decide) (by decide)
  · rw [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,k1,k2,k6,k7,k14,k15,h.ram]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
