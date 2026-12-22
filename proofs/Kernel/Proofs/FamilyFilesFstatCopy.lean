import Kernel.Proofs.FamilyFilesStatTransfer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem ip202c9b : Site 0x202c9b (Form.lea 0x48 2 (.base 5 (.d8 0xc8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202c9f : Site 0x202c9f (Form.imm32 0xb9 0x20) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ca4 : Site 0x202ca4 (Form.move 0x48 0xde) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202ca7 : Site 0x202ca7 (Form.call 0x2ee4) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

structure FstatSaved (rs : Direct.ProcessRun.Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fef8 64 = rs[3]
  stride : memLoad m 0x123ff08 64 = rs[15]
  ret : memLoad m 0x123ff18 64 = 0x200cae

structure FstatPacked (rs : Direct.ProcessRun.Regs) (x : View) : Prop where
  pc : x.pc = 0x202c9b
  sp : x.regs[4] = 0x123fed0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = rs[2]
  proc : x.regs[7] = rs[7]
  caller : x.regs[15] = rs[7]

variable {rs : Direct.ProcessRun.Regs} {m t : Ram} {x y : View}

theorem FstatSaved.frame (a : FstatSaved rs m) (fr : Frame copy32Keep m t) : FstatSaved rs t :=
  ⟨(copy32Saved fr _ (by decide) (by decide)).trans a.bx,
    (copy32Saved fr _ (by decide) (by decide)).trans a.stride,
    (copy32Saved fr _ (by decide) (by decide)).trans a.ret⟩

theorem FstatPacked.call (a : FstatPacked rs x) :
    Framed.Proof 4 x (fun z => Copy32 rs[7] rs[2] rs[7] 0x202cac z ∧ Frame statKeep x.ram z.ram) := by
  have bp := a.bp
  have sp := a.sp
  apply AvoidCert.atPc a.pc
  slot_avoid_step (stamp _ _ ip202c9b rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip202c9f rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip202ca4 rfl sameMx rfl) with [bp,sp]
  refine AvoidCert.call (stamp _ _ ip202ca7 rfl sameMx rfl) 0x205b90 0x202cac
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp,by simpa using a.proc,by simpa using a.bx,by simp,
    by simp,by simpa using a.caller,?_⟩,?_⟩
  · exact word64_at _ _ _
  · exact statStore _ (.refl _) (by decide) (by decide)

theorem Copied32.finishFstat (out : Copied32 m rs[7] 0x202cac x) (old : FstatSaved rs m) :
    Framed.Proof 6 x (StatReturn rs x.ram x.regs[0]) := by
  have save := old.frame out.frame
  have sp := out.sp
  apply AvoidCert.atPc out.pc
  slot_avoid_step (stamp _ _ ip202cac rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202cb0 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip202cb1 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip202cb3 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip202cb5 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202cb6 rfl sameMx rfl) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact save.ret
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simpa using save.bx,by simpa using save.stride,by simp,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
