import Kernel.Proofs.PrepNmiRenew
import Kernel.Proofs.PrepNmiEntry
import Kernel.Proofs.PrepCertBoundary
import Kernel.Proofs.PrepJoinRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {e : PlatformEnv} {hw : GrubBoot.Hardware} {w : InitialWorld} {l : GrubBoot.Loader}
variable {original : Ram} {early : Bool} {s u : GrubBoot.State}

theorem scheduled (he : EnvValid c6iMetalLayout e)
    (h : PrepCert.Boundary e hw (Normal s.cpu)) (safe : PrepPlan.Safe w l original s)
    (ctx : Context early (Normal s.cpu)) (active : GrubBoot.terminal s = false)
    (a b : Option AsyncSignal) (pending : (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event) :
    let d := pause early a s
    let u := resume s d b
    PrepPlan.Move e hw a s d ∧ PrepPlan.Safe w l original d ∧
    PrepPlan.Move e hw b d u ∧ PrepPlan.Safe w l original u ∧
    PrepCert.Boundary e hw (Normal u.cpu) ∧ Context early (Normal u.cpu) := by
  have start : Start early s.cpu := ⟨h.code,ctx,h.run,h.aet,h.masked,h.free,safe.text⟩
  obtain ⟨first,hs,second,hu,r,c⟩ := start.scheduled he h.atTime safe active a b pending
  refine ⟨first,hs,second,hu,?_,r.ctx⟩
  exact ⟨r.code,c,r.run,r.aet,r.masked,r.free,r.ctx.vmx,resume_kind early s a b⟩

theorem roundtripRep (he : EnvValid c6iMetalLayout e)
    (h : PrepCert.Boundary e hw (Normal s.cpu)) (safe : PrepPlan.Safe w l original s)
    (ctx : Context early (Normal s.cpu)) (active : GrubBoot.terminal s = false)
    (a b : Option AsyncSignal) (pending : (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event) :
    ∃ t u, PrepPlan.Move e hw a s t ∧ PrepPlan.Safe w l original t ∧
      PrepPlan.Move e hw b t u ∧ PrepPlan.Safe w l original u ∧
      PrepCert.Boundary e hw (Normal u.cpu) ∧ Context early (Normal u.cpu) ∧
      RestoredRep early s u ∧ (b = none → u.cpu.Current_Event ≠ .NMI_Event) := by
  obtain ⟨first,hs,second,hu,ready,c⟩ := scheduled he h safe ctx active a b pending
  exact ⟨_,_,first,hs,second,hu,ready,c,restoredRep early s a b,resume_event early s a b⟩

theorem roundtrip (he : EnvValid c6iMetalLayout e)
    (h : PrepCert.Boundary e hw s.cpu) (safe : PrepPlan.Safe w l original s)
    (ctx : Context early s.cpu) (active : GrubBoot.terminal s = false)
    (a b : Option AsyncSignal) (pending : (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event) :
    ∃ t u, PrepPlan.Move e hw a s t ∧ PrepPlan.Safe w l original t ∧
      PrepPlan.Move e hw b t u ∧ PrepPlan.Safe w l original u ∧
      PrepCert.Boundary e hw u.cpu ∧ Context early u.cpu ∧
      Restored early s u ∧ (b = none → u.cpu.Current_Event ≠ .NMI_Event) := by
  have rep : s.cpu.Repeat_String_Operation = false := h.run.repeatClear
  have rf : s.cpu.RFLAGS.extractLsb' 16 1 = 0 := h.run.rf.1
  have eq := normal_eq rep rf
  have start : PrepCert.Boundary e hw (Normal s.cpu) := eq.symm ▸ h
  have extra : Context early (Normal s.cpu) := eq.symm ▸ ctx
  obtain ⟨first,hs,second,hu,ready,c⟩ := scheduled he start safe extra active a b pending
  have r := restored early s a b rep
  have final := normal_eq (resume_rep early s a b) (by rw [r.flags]; exact rf)
  rw [final] at ready c
  exact ⟨_,_,first,hs,second,hu,ready,c,r,resume_event early s a b⟩

end Kernel.Proofs.Direct.PrepNmi
