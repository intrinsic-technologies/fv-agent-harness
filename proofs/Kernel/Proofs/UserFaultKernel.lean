import Kernel.Proofs.UserFaultDeliver
import Kernel.Proofs.UserFaultKernelStack
import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.UserRunFinish

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false
set_option pp.maxSteps 280

def kernelFrame (s : BusCpu) : Payload :=
  .ofState s true (if s.Repeat_String_Operation then BitVec.or s.RFLAGS 0x10000 else s.RFLAGS)
    s.RIP none

theorem debugHardware : Hardware 1 := by unfold Hardware; decide

theorem kernel_image (s : BusCpu) :
    exceptionFrame (UserRun.debugException s) debugInfo = kernelFrame s := rfl

noncomputable def kernelDebugExit (s : BusCpu) : BusCpu :=
  {finishFault (faultExit (UserRun.debugException s) false debugInfo debugHardware) with SS := s.SS}

theorem kernel_external (s : BusCpu) :
    (kernelDebugExit s).external = (kernelFrame s).stores s.external := by
  change (exceptionFrame (UserRun.debugException s) debugInfo).stores s.external = _
  rw [kernel_image]

theorem kernel_gpr (s : BusCpu) :
    (kernelDebugExit s).GPR = Vector.set s.GPR (gprIndex 4) 0x121ffd8 := by
  change Vector.set s.GPR (gprIndex 4) (exceptionFrame (UserRun.debugException s) debugInfo).sp = _
  rw [kernel_image]
  have pos : (kernelFrame s).sp = 0x121ffd8 := by
    change (0x1220000 - 8 - 8 - 8 - 8 - 8 : Addr) = _
    decide
  rw [pos]

theorem kernel_busLock (s : BusCpu) :
    (kernelDebugExit s).IA32_DEBUGCTL.extractLsb' 2 1 = s.IA32_DEBUGCTL.extractLsb' 2 1 := by
  change (Runtime.setSlice (Runtime.setSlice (Runtime.setSlice s.IA32_DEBUGCTL 1 1 0)
    0 1 0) 1 1 0).extractLsb' 2 1 = _
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  subst j
  simp only [BitVec.getLsbD_extractLsb',Nat.add_zero]
  iterate 3 rw [getLsbD_setSlice_one _ _ _ _ (by decide)]

theorem kernel_frame (s : BusCpu) (cs : s.CS = SysTransition.entryCS) (ss : s.SS = kss)
    (rip : s.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip) :
    kernelFrame s = ⟨true,16,regRsp s,
      if s.Repeat_String_Operation then BitVec.or s.RFLAGS 0x10000 else s.RFLAGS,
      8,Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip,none⟩ := by
  unfold kernelFrame Payload.ofState
  rw [cs,ss,rip]
  rfl

variable {s : BusCpu} [inst : Bindings]

theorem kernel_vector (hc : RunNmi.Access inst s) (h : Tables s)
    (back : UserRun.TrapBacked s.external.ram) (more : Installed s.external.ram)
    (active : s.Thread_Status = .THREAD_ACTIVE) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (priv : s.CPL = 0) (cs : s.CS = SysTransition.entryCS) (ss : s.SS = kss)
    (cause : s.Execution_Debug_Cause = .Debug_Trap) :
    (Handle_Vectored_Event .Hardware_Exception 1 0 s.RIP).run s =
      (.ok (),{vectorEnd s 1 (exceptionFrame s debugInfo) with SS := s.SS}) := by
  let ev := Vectored_Event_Type.Hardware_Exception
  have load : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs := by
    rw [cs]
    exact SysTransition.loaded_entryCS
  have ht : Tables (gateStart s ev) := ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩
  have hv := debugHardware
  have hf := flag_save (s := disarm s ev) hv (by
    intro _
    change s.Execution_Debug_Cause ≠ _
    rw [cause]
    decide)
  have hp := push_error hv (disarm_mode hc.machine ev)
  refine vector hc h more active vm load (ev := ev) (.inl rfl) 1 0 s.RIP
    (savedFlags s 1) false hf hp ?_
  have hr := switch_kernel (gate_access hc ev) ht back more rfl priv ss (savedFlags s 1) s.RIP
  rw [show image (gateStart s ev) true (savedFlags s 1) s.RIP false 0 =
      exceptionFrame s debugInfo from rfl] at hr
  exact hr

theorem kernel_handle (hc : RunNmi.Access inst s) (h : Tables s)
    (back : UserRun.TrapBacked s.external.ram) (more : Installed s.external.ram)
    (active : s.Thread_Status = .THREAD_ACTIVE) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (priv : s.CPL = 0) (cs : s.CS = SysTransition.entryCS) (ss : s.SS = kss)
    (cause : s.Execution_Debug_Cause = .Debug_Trap) (con : s.Concurrent_Exception.valid = false) :
    (Handle_Exception 1 0 0).run s =
      some (.ok (),{faultExit s false debugInfo debugHardware with SS := s.SS}) := by
  let a := prepared s false 1 0
  have m := hc.machine
  have ha : RunNmi.Access inst a :=
    ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,
      m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,hc.flat,hc.cpl,hc.debug,hc.boot,hc.root⟩
  have ht : Tables a := ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩
  obtain ⟨lam,feat⟩ := m.env.features s CPUID_LAM_Encoding
  refine handle (t := {vectorEnd a 1 (exceptionFrame a debugInfo) with SS := a.SS})
    m hc.flat con hc.debug feat (by decide) ?_
  unfold Handle_Vectored_Event.interpreted
  spec_bind_with (check_vector a (v := 1) (by decide))
  exact kernel_vector ha ht back more active vm priv cs ss cause

end Kernel.Proofs.Direct.UserFault
