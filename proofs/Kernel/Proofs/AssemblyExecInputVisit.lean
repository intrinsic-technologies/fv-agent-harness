import Kernel.Proofs.AssemblyVisitUses
import Kernel.Proofs.AssemblyExecInputEffects
import Kernel.Proofs.AssemblyPhysicalFamily
import Kernel.Proofs.AssemblyServiceRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep costCarry)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n t : Nat} {i : Fin 16} {ip : Addr}

theorem dispatchPhysical (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) :
    ∃ cost, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun k a => AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) k a) := by
  obtain ⟨cost,_,first⟩ := call.entryDriverChecked
  have hb := entry.here.boot
  have plan := ordinaryCallPlan entry.backedVisit.forgetBacking (debugProtection hb)
    first.history fun hit => .inl (.inl hit)
  refine ⟨cost,plan.weaken ?_⟩
  rintro k a ⟨path,_,dispatch⟩
  exact ⟨dispatch,path.map (fun _ _ _ _ _ hit => .inl hit.1.1),
    path.map (fun _ _ _ _ _ hit => (Prefix.passive (b := b) hb.1 (.inl hit)).1)⟩

theorem execOrigin (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (path : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) k a) :
    ServiceOrigin w e sig b k a := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered entry.here.boot chk
    entry.here.covered entry.src.registered
  exact ⟨_,_,dev,reg,entry.here.covered,path⟩

theorem PreCheckS.physical {start : Nat} {Q : Resume.Post}
    (at0 : Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut VisitInvariant w e sig b start k a)
    (seen : ∃ q ≤ k, (traceWith e sig b q).cpu.CPL = 3)
    (origin : ServiceOrigin w e sig b k a) (mem : restricted w a.cpu.external)
    (run : Resume.PlanCost e sig (PreCheckS i w e sig) n k a Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n k a
      (fun l c => Q l c ∧ k + n ≤ l ∧ ExecSpan w e sig b k a l c ∧
        Span e sig (RunService.GuardedCpu w e sig) k a l c) := by
  have actual := at0.actual
  subst a
  have hb := at0.boot
  have carried := costCarry (X := fun _ x _ _ => restricted w x.cpu.external)
    (H := fun _ y => restricted w y.cpu.external) run mem fun edge hit keep =>
      ⟨keep,PreCheckS.restrictedStep b hb.1 keep edge hit⟩
  have lifted := origin.guardPlan hb at0.covered at0.balance (at0.extra seen).calibrated at0.held
    carried.history (fun edge hit => PreCheckS.checked b hb.1 hit.2 edge hit.1)
    (fun _ _ edge hit => (PreCheckS.effects hb hit.2 edge hit.1).update)
  apply lifted.weaken
  rintro l c ⟨path,time,out,_⟩
  exact ⟨out,time,(preCheckSpan b hb.1 mem (path.map fun _ _ _ _ _ hit => hit.1.old)).1,
    path.map fun _ _ _ _ edge hit => (PreCheckS.checked b hb.1 hit.2 edge hit.1).2⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
