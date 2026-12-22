import Kernel.Proofs.TrapLandingRegistry
import Kernel.Proofs.SysTransitionPidOwner
import Kernel.Proofs.SlotModelHistoryCut
import Kernel.Proofs.SysTransitionPidReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field Roles)
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n t : Nat} {b c d a : PlatformState} {i : Fin 16} {ip : Addr}

structure PidVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr)
    (l : Nat) (d : PlatformState) : Prop where
  issued : IssuedCall w e sig b j i n ip
  number : regRax (traceWith e sig b j).cpu = 31
  route : ∃ k a, Span e sig (Visits.Controlled (Logged.Checked w e sig))
    (j+1) (traceWith e sig b (j+1)) k a ∧
    History.Scheduled w e sig b j i ip k a 202 (History.pid (traceWith e sig b) j i) l d

theorem PidVisit.queued (h : PidVisit w e sig b j n i ip l d) :
    Queued w e (traceWith e sig b) j i (pidValue (traceWith e sig b j) i) d := by
  obtain ⟨_,_,_,out⟩ := h.route
  exact out.queued

theorem PidVisit.steps (h : PidVisit w e sig b j n i ip l d) :
    Span e sig (DispatchStep w e sig) (j+1) (traceWith e sig b (j+1)) l d := by
  obtain ⟨_,_,path,out⟩ := h.route
  exact (path.map (Q := DispatchStep w e sig) (fun _ _ _ _ _ s => .inl s.1.1.1)).trans
    (out.dispatch.path.map fun _ _ _ _ _ s => .inr s.kernel)

theorem PidVisit.registry {owners : FsRun.Owners} (h : PidVisit w e sig b j n i ip l d)
    (old : FsRun.Channels (traceWith e sig b) j owners) :
    Roles (traceWith e sig b) l ∧ FsRun.Channels (traceWith e sig b) l owners := by
  obtain ⟨_,_,path,out⟩ := h.route
  obtain ⟨roles,channels⟩ := h.issued.registry (path.map fun _ _ _ _ _ hit => hit.1) old
  exact ⟨out.roles roles,out.channels roles channels⟩

theorem IssuedCall.getpidHistory (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (fun u x y o =>
        Visits.Controlled (Logged.Checked w e sig) u x y o ∨ History.Step w e sig u x y o)
        cost (j+1) (traceWith e sig b (j+1)) (PidVisit w e sig b j n i ip) := by
  obtain ⟨cost,sz,plan⟩ := h.entryControl
  let check : Check := fun u x y o =>
    Visits.Controlled (Logged.Checked w e sig) u x y o ∨ History.Step w e sig u x y o
  refine ⟨cost+202,by omega,?_⟩
  apply (plan.history.map (Q := check) (fun _ _ _ _ _ s => .inl s)).bind
  rintro k a ⟨path,_,src⟩
  apply ((History.getpidPlan src h.env nr).map (Q := check) (fun _ _ _ _ _ s => .inr s)).weaken
  exact fun out => ⟨h,nr,k,a,path,out⟩

theorem IssuedCall.getpid (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (DispatchStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (PidVisit w e sig b j n i ip) := by
  obtain ⟨cost,sz,plan⟩ := h.getpidHistory nr
  refine ⟨cost,sz,plan.map ?_⟩
  rintro _ _ _ _ _ (step|step)
  · exact .inl step.1.1.1
  · exact .inr step.request.kernel

theorem getpid (p : Resume.Boundary (RunPrefix I) w e sig b j c)
    (src : UserRun.AtUser w sig j i c)
    (ret : UserRun.Retired w e sig j c i
      (UserRun.callResult (input e (raiseSignal (sig j) c)) n ip))
    (roles : Roles (traceWith e sig b) j) (run : field c i lm.procStateOff = 1)
    (cur : ramReadU32 c.cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (nr : regRax c.cpu = 31) :
    ∃ cost, (cost = 203 ∨ cost = 216) ∧
      Resume.PlanCost e sig (RunEdge w e sig) cost j c (PidVisit w e sig b j n i ip) := by
  have h := issuedCall p src ret roles run cur
  obtain ⟨cost,sz,plan⟩ := h.getpid (by rw [p.atIndex]; exact nr)
  refine ⟨1+cost,by omega,(userIssue p src ret).bind ?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact plan.map fun _ _ _ _ _ step => step.run

end Kernel.Proofs.Direct.SlotModel.SysTransition
