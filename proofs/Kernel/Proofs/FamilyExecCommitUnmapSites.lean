import Kernel.Proofs.FamilyExecCommitRetain

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule RoleLoader.ip2016dd
slot_rule RoleLoader.ip2016e1
slot_rule RoleLoader.ip2016e4
slot_rule RoleLoader.ip2016e7
slot_rule RoleLoader.ip2016ea
slot_rule RoleLoader.ip2016ef
slot_rule RoleLoader.ip2016f2
slot_rule RoleLoader.ip2016f5
slot_rule RoleLoader.ip2016f8
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y : View} {i : Fin 16}

theorem ImageCommitStart.save (h : ImageCommitStart i x) :
    Journal.Cert 7 x (Direct.UserCopy.Pushed 0x2016d0 0x123fe68 x) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.pushBP Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.setBP Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.push15 Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.push14 Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.push13 Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.push12 Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ (SlotModel.UserCopy.pushBX Direct.RoleLoader.commit_pushes)
    rfl unchanged) with [h.sp]
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,by simp [Direct.UserCopy.saved]⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem execUnmapSetup (h : Direct.UserCopy.Pushed 0x2016d0 0x123fe68 x y) :
    Journal.Cert 5 y (Direct.RoleLoader.UnmapCall 0x123fe40 x) := by
  have pc : y.pc = 0x2016dd := h.pc
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016dd rfl unchanged) with [Direct.Form.subImm8,Direct.Form.sub_value,h.sp]
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016e1 rfl unchanged) with []
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016e4 rfl unchanged) with []
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016e7 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ SlotModel.RoleLoader.ip2016ea rfl unchanged) 0x205620 0x2016ef
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact Journal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp [h.bp],?_,?_,?_,?_,by simp [h.mem]⟩
  · simpa using h.regs 7 (by decide) (by decide)
  · simpa using h.regs 7 (by decide) (by decide)
  · simpa using h.regs 2 (by decide) (by decide)
  · simpa using h.regs 6 (by decide) (by decide)

theorem ImageCommitStart.unmapCall (h : ImageCommitStart i x) :
    Journal.Cert 12 x (Direct.RoleLoader.UnmapCall 0x123fe40 x) :=
  Journal.Cert.bind (m := 5) h.save fun _ p => execUnmapSetup p

theorem execLoadSetup (pc : x.pc = 0x2016ef) (sp : x.regs[4] = 0x123fe40 + 16) :
    Journal.Cert 4 x (Direct.RoleLoader.LoadCall 0x123fe40 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016ef rfl unchanged) with []
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016f2 rfl unchanged) with []
  slot_avoid_step (mark _ _ SlotModel.RoleLoader.ip2016f5 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ SlotModel.RoleLoader.ip2016f8 rfl unchanged) 0x2062b0 0x2016fd
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact Journal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,by simp,by simp,?_,by simp [sp]⟩
  intro j hj keep
  simp at keep
  obtain ⟨a,b,c,d⟩ := keep
  simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
