import Kernel.Proofs.RunGuardDispatch
import Kernel.Proofs.UserRunChosen

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {later : Invariant}
  {b x : PlatformState} {k j : Nat} {ip : Addr}

theorem FirstDevice.registration (h : FirstDevice e sig b k x) :
    RunService.Registration e sig b k x := by
  obtain ⟨up,d⟩ := h
  cases up
  · exact .inl d
  · exact RunService.Managed.registration d

variable [Kernel.Proofs.NetworkConfig]

theorem RequestAt.slots (h : RequestAt w e sig b k x) :
    FirstSlots x ∧ ProcessRun.field x 0 ProcessRun.lm.procPidOff = 1 ∧
      ProcessRun.field x 1 ProcessRun.lm.procStateOff = 1 := by
  obtain ⟨_,_,start,path⟩ := h.prior
  exact FirstStop.atIssue start path

theorem EnteredCall.spans (h : EnteredCall w e sig b j ip) :
    ∃ i a, Assembly.Chosen FirstStop w e sig b i a ∧ traceWith e sig b i = a ∧
      Span e sig (UserRun.UserEdge w e sig b 0) i a j (traceWith e sig b j) ∧
      Span e sig (UserRun.UserEdge w e sig b 0) i a (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨i,a,start,path⟩ := h.origin.prior
  obtain ⟨_,_,_,out,_⟩ := start.2.landing
  exact ⟨i,a,start,out.state,path,path.snoc h.step.edge h.log⟩

theorem EnteredCall.after (h : EnteredCall w e sig b j ip) :
    let d := traceWith e sig b (j+1)
    FirstSlots d ∧ ProcessRun.field d 0 ProcessRun.lm.procPidOff = 1 ∧
      ProcessRun.field d 1 ProcessRun.lm.procStateOff = 1 ∧ RunService.Registration e sig b (j+1) d := by
  obtain ⟨_,_,start,_,_,full⟩ := h.spans
  obtain ⟨slots,pid,peer⟩ := FirstStop.atIssue start full
  exact ⟨slots,pid,peer,h.device.registration⟩

end Kernel.Proofs.Direct.RunGuardCold
