import Kernel.Proofs.UserFaultLeafGuard
import Kernel.Proofs.RunGuardPhysicalReapCarry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalTick VisitInvariant)
open SlotModel.TrapLanding.Protection (LeafLand)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {start j k cost : Nat} {o : StepObs} {T : Check} {V : Resume.Post}
  {v : Fin 16}

theorem TickFacts.visitCarry (facts : TickFacts w e sig b T)
    (kernelEnd : ∀ {k a c o}, T k a c o → c.cpu.CPL = 0)
    (cut : AtCut VisitInvariant w e sig b start j a)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a) :
    SegCarry VisitInvariant T w e sig b j a := by
  refine ⟨fun h => h.calibrated,?_⟩
  intro t _ path edge step h
  have hb := cut.boot
  obtain ⟨strong,cpu⟩ := facts.check hb.1 edge step
  have acc := facts.accounts hb.1 step
  refine VisitInvariant.afterRoles hb edge cpu strong.1.2 (kernelEnd step)
    (fun f => f.frame (facts.roles step) (acc.mono fun _ hp => .inl hp)) (fun _ => .inr ?_)
    (acc.mono fun _ hp => .inr (.inl hp)) h
  exact ⟨j,a,dev,reg,cut.covered,path.map fun _ _ _ _ e' s => (facts.check hb.1 e' s).2⟩

theorem TickFacts.visitPlan (facts : TickFacts w e sig b T)
    (kernelEnd : ∀ {k a c o}, T k a c o → c.cpu.CPL = 0)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig T cost k x V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost k x V :=
  (facts.visitCarry kernelEnd cut dev reg).plan facts cut seen dev reg path

theorem leafLandEnd (step : LeafLand w e sig k a c o) : c.cpu.CPL = 0 := by
  rcases step.1.1.1.1.1 with p | ⟨_,_,p⟩
  · exact p.priv.2
  · exact p.priv.2

theorem dispatchEnd (step : SlotModel.Trap.MxOther Registry.PC.FaultLeaf.DispatchKeep w e sig k a c o) :
    c.cpu.CPL = 0 :=
  step.1.1.1.1.1.priv.2

theorem trapLeafEnd (step : TrapLeafTick w e sig k a c o) : c.cpu.CPL = 0 :=
  step.elim leafLandEnd dispatchEnd

theorem installEnd (step : FaultInstallStep w e sig v k a c o) : c.cpu.CPL = 0 := by
  rcases step with ⟨t,_⟩ | s
  · rcases t.1.1 with ⟨d,_⟩ | ⟨q,_⟩
    · exact d.priv.2
    · exact q.priv.2
  · exact s.root.1.1.1.priv.2

theorem richEnd (step : FaultRichTick w e sig k a c o) : c.cpu.CPL = 0 :=
  step.1.1.1.1.priv.2

end Kernel.Proofs.Direct.RunGuardCold
