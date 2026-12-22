import Kernel.Proofs.UserFaultSwitch
import Kernel.Proofs.RunNmiGate

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open X86.Runtime (Bits assignSlice)
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option pp.structureInstances false
set_option pp.maxSteps 280

variable {s : BusCpu} [inst : Bindings]

theorem kernel_control (hc : Walk.Machine inst s) (ring : s.CPL = 0) :
    (get : Walk.Action BusCpu).run s =
      (.ok {s with CPL := 0, IA32_EFER := {s.IA32_EFER with LMA := 1}},s) := by
  rw [← ring,← hc.lma]
  rfl

theorem switch_kernel (hc : RunNmi.Access inst s) (h : Tables s)
    (back : UserRun.TrapBacked s.external.ram) (more : Installed s.external.ram)
    (commit : s.Committed_To_Task_Switch = false) (priv : s.CPL = 0)
    (ss : s.SS = kss) (flags ip : Addr) :
    (switchStack .Hardware_Exception (RunNmi.gate 1) flags ip false 0 (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 1)).run
      (afterGates s) = (.ok (),{vectorEnd s 1 (image s true flags ip false 0) with SS := s.SS}) := by
  let b := afterGates s
  let z := dataAccess b "load"
  have hb : RunNmi.Access inst b := hc.same rfl rfl
  have hz : RunNmi.Access inst z := hb.same rfl rfl
  have tb : Tables b := h.transfer_eq rfl rfl
  obtain ⟨null,test⟩ := selector_check b.SS
  have val : (Runtime.readInitialized b.SS.descriptor_valid : Walk.Action Bool).run b =
      (.ok true,b) := by rw [show b.SS = kss from ss]; rfl
  have ctrl := kernel_control hb.machine priv
  have dpl (t : BusCpu) :
      (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run t =
        (.ok 0,t) := rfl
  have stack : s.SS.is_stack = some true := by rw [ss]; rfl
  have ev : Synchronous .Hardware_Exception := .inl rfl
  have ist : (Segment_Descriptor.IST.partial (RunNmi.gate 1).descriptor :
      Walk.Action (BitVec 3)).run b = (.ok 1,b) := RunNmi.gateIst b 1
  let err := Runtime.setSlice s.Default_Error_Code 0 1 (ext .Hardware_Exception)
  unfold switchStack
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok test b)
  spec_bind_with (get_run b)
  spec_bind_with val
  rw [no_invalid]
  spec_bind_with (liftM_run_of_ok (show Is_Non_Conforming_Code_Segment kcs = .ok true from rfl) b)
  spec_bind_with (dpl b)
  spec_bind_with ctrl
  spec_bind_with (get_run b)
  spec_bind_with (get_run b)
  spec_bind_with (Nmi.rstack b)
  spec_bind_with (liftM_run_of_ok ev.limit_bit b)
  spec_bind_with ctrl
  spec_bind_with ist
  spec_bind_with ist
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok (tss_limit tb 0x24 (.inr rfl)) b)
  spec_bind_with (get_run b)
  spec_bind_with (ist1 hb tb more)
  spec_bind_with (dpl z)
  spec_bind_with (kernel_control hz.machine priv)
  spec_bind_with (kernel_control hz.machine priv)
  spec_bind_with (RunNmi.gateSize hz 1)
  spec_bind_with (liftM_run_of_ok ev.external_bit z)
  spec_bind_with (set_ext s (ext .Hardware_Exception))
  refine Eq.trans (sized64 (before_access hc err).machine _ _ _ _ _ _ _ _ _ _) ?_
  rw (config := {transparency := .default})
    [show assignSlice (0x1220000 : Addr) 0 4 (0 : Bits 4) = (0x1220000 : Addr) by decide]
  exact save hc back commit (.inl priv) ev (RunNmi.gate 1) s.SS stack true
    flags ip false 0 err 1 (target_low 1)

end Kernel.Proofs.Direct.UserFault
