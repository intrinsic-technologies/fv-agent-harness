import Kernel.Proofs.FlowCertFeatureCall
import Kernel.Proofs.FlowCertFeatureStack
import Kernel.Proofs.FlowCertFeaturePayload

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View}

theorem getGroupsGuard (pc : x.pc = 0x209a8e) (sp : x.regs[4] = 0x123fd60)
    (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 15 x (FeatureCall getGroupsReq x) := by
  refine (getGroupsStack pc bp).bind (m := 5) ?_
  rintro _ rfl
  guard_flow_209ae8 [sp,bp]
  apply NicExec.GuardCert.done
  refine featureCall (m := featureStart x.ram 0x123fde0 8 26) (op := 8) (id := 26)
    (a := 0) (b := 0) ?_ ?_ rfl (by decide) (by decide) ?_ ?_
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [sp,getGroupsReq,bump]
    · simp [bp,getGroupsReq]
    · simp [getGroupsReq,bump]
    · simp [getGroupsReq]
    · simp
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨_,n1,n2,n4,n6,n7⟩ := keep
      simp [Ne.symm n1,Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp only [sp]
    rfl
  · exact featureGetBytes x.ram (a := 0x123fde0) (by decide)
  · exact featureStartFrame x.ram (a := 0x123fde0) (by decide) 8 26

theorem setGroupsGuard (pc : x.pc = 0x209b2a) (sp : x.regs[4] = 0x123fd60)
    (bp : x.regs[5] = 0x123fe80) (ax : x.regs[0] = 0x1f) :
    NicExec.GuardCert 17 x (FeatureCall setGroupsReq x) := by
  refine (setGroupsStack pc bp).bind (m := 6) ?_
  rintro _ rfl
  guard_flow_209b79 [sp,bp,ax]
  apply NicExec.GuardCert.done
  refine featureCall (m := featureBody x.ram 0x123fe20 9 26 0 0x1f) (op := 9) (id := 26)
    (a := 0) (b := 0x1f) ?_ ?_ rfl (by decide) (by decide) ?_ ?_
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [sp,setGroupsReq,bump]
    · simp [bp,setGroupsReq]
    · simp [setGroupsReq,bump]
    · simp [setGroupsReq]
    · simp
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨_,n1,n2,n4,n6,n7⟩ := keep
      simp [Ne.symm n1,Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp only [sp]
    rfl
  · exact featureBodyBytes x.ram (a := 0x123fe20) (by decide) 9 26 0 0x1f
  · exact featureBodyFrame x.ram (a := 0x123fe20) (by decide) 9 26 0 0x1f

theorem setMtuGuard (pc : x.pc = 0x209ba6) (sp : x.regs[4] = 0x123fd60)
    (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 17 x (FeatureCall setMtuReq x) := by
  refine (setMtuStack pc bp).bind (m := 5) ?_
  rintro _ rfl
  guard_flow_209bfc [sp,bp]
  apply NicExec.GuardCert.done
  refine featureCall (m := featureBody x.ram 0x123fe20 9 14 1500 0) (op := 9) (id := 14)
    (a := 1500) (b := 0) ?_ ?_ rfl (by decide) (by decide) ?_ ?_
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [sp,setMtuReq,bump]
    · simp [bp,setMtuReq]
    · simp [setMtuReq,bump]
    · simp [setMtuReq]
    · simp
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨_,n1,n2,n4,n6,n7⟩ := keep
      simp [Ne.symm n1,Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp only [sp]
    rfl
  · exact featureBodyBytes x.ram (a := 0x123fe20) (by decide) 9 14 1500 0
  · exact featureBodyFrame x.ram (a := 0x123fe20) (by decide) 9 14 1500 0

theorem disableGuard (pc : x.pc = 0x2092b0) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) (r14 : x.regs[14] = 0xa8000040) :
    NicExec.GuardCert 17 x (FeatureCall disableReq x) := by
  refine (disableStack pc bp).bind (m := 5) ?_
  rintro _ rfl
  guard_flow_209306 [sp,bp,r14]
  apply NicExec.GuardCert.done
  refine featureCall (m := featureBody x.ram 0x123ff60 9 26 0 0) (op := 9) (id := 26)
    (a := 0) (b := 0) ?_ ?_ rfl (by decide) (by decide) ?_ ?_
  · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [sp,disableReq,bump]
    · simp [bp,disableReq]
    · simp [disableReq,bump]
    · simp [disableReq]
    · simp
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨_,n1,n2,n4,n6,n7⟩ := keep
      simp [Ne.symm n1,Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp only [sp]
    rfl
  · exact featureBodyBytes x.ram (a := 0x123ff60) (by decide) 9 26 0 0
  · exact featureBodyFrame x.ram (a := 0x123ff60) (by decide) 9 26 0 0

end Kernel.Proofs.Direct.FlowCert
