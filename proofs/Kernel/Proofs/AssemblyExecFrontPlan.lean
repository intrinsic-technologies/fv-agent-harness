import Kernel.Proofs.AssemblyExecFrontPost
import Kernel.Proofs.AssemblyExecInputDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open Assembly.Slice (ExecClosed)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (PreCheckS PreResult)

theorem execAtDispatchExact
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) k)
    (ent : AtDispatchEntry w e sig b k i ip j a)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) j a)
    (phys : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) j a)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) j a) :
    PhysicalPlan VisitInvariant w e sig b (ExecFrontExact w e sig b k i ip) j a := by
  have hb := entry.here.boot
  have mem := entry.here.restricted
  have prefixSteps : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (k+1)
      (traceWith e sig b (k+1)) j a := pre.map fun _ _ _ _ _ hit => .inl hit
  have hm : restricted w a.cpu.external :=
    prefixSteps.fold (fun _ d => restricted w d.cpu.external) mem
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  have reg : regRax (traceWith e sig b k).cpu = 23 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨cost,pos,run⟩ := ExecPre.dispatchDecisionS hb.2.1 (kernelHandler hb.2.1)
    entry.src call mem pre ent reg cap
  have at0 := entry.backedVisit.forgetBacking.cut phys
  have decision := PreCheckS.physical at0 ⟨k,at0.order,entry.src.user.cpu.ready.slot.user.cpl⟩
    (ExecPre.execOrigin entry guarded) hm run
  suffices ∃ m, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (cost+m) j a
      (ExecFrontExact w e sig b k i ip) by
    obtain ⟨m,plan⟩ := this
    exact ⟨cost+m,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable decision.history
  rintro l c ⟨path,_,out,time,span,guard⟩
  have lo := pre.fold (fun q _ => k+1 ≤ q) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  exact afterDecisionExact entry call pre ent nr span (by omega) out
    (phys.trans path) (guarded.trans guard)

theorem execFrontExact
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) k) :
    PhysicalPlan VisitInvariant w e sig b (ExecFrontExact w e sig b k i ip)
      (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨cost,run⟩ := ExecPre.dispatchPhysical entry call
  obtain ⟨m,pos,plan⟩ := ProcessExit.bindPositive (S := ExecFrontExact w e sig b k i ip)
    run.history fun out =>
      execAtDispatchExact entry call nr cap out.2.2.1 out.2.2.2.1 out.1 out.2.2.2.2
  exact ⟨cost+m,by omega,plan⟩

theorem execFrontPlan
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) k) :
    PhysicalPlan VisitInvariant w e sig b (ExecFrontPost w e sig b k i ip)
      (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨cost,pos,plan⟩ := execFrontExact entry call nr cap
  exact ⟨cost,pos,plan.weaken fun out => out.1⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
