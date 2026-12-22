import Kernel.Proofs.FlowCertAssemblyUserMove
import Kernel.Proofs.RunServiceAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

variable {S : Invariant}

theorem User.registeredAfter (src : User w e sig b k x i) (p : Here w e sig b k x)
    (reg : RunService.Registration e sig b k x)
    (tr : UserRun.Transition w e sig b k x i y o) (chk : UserRun.Checked w e sig b k x i) :
    UserRun.UserEdge w e sig b i k x y o ∧ Stop w e sig b (k+1) y ∧
      Device w e sig b (k+1) y ∧ RunService.Registration e sig b (k+1) y := by
  obtain ⟨device,after⟩ := src.system.device.transition p.boot tr reg
  refine ⟨tr.userEdge p chk src.system.device.boundary,?_,device,after⟩
  rcases src.route p tr chk with cut | ⟨_,missing⟩
  · exact cut
  · exact (missing device).elim

theorem User.registeredStep (src : User w e sig b k x i) (p : Here w e sig b k x)
    (reg : RunService.Registration e sig b k x) :
    (UserRun.Step w e sig b k x i ∧
      ∀ {y o}, Edge e sig k x y o → UserRun.UserEdge w e sig b i k x y o ∧
        Stop w e sig b (k+1) y ∧ Device w e sig b (k+1) y ∧
          RunService.Registration e sig b (k+1) y) ∨
      UserRun.Remaining i e (raiseSignal (sig k) x) := by
  apply (src.cpu.stepCases p src.system.tables).imp_left
  intro step
  refine ⟨step,?_⟩
  intro y o edge
  exact src.registeredAfter p reg (step.retired edge) step.checked

theorem User.registeredMove (src : User w e sig b k x i) (p : Here w e sig b k x)
    (reg : RunService.Registration e sig b k x)
    (next : let y := traceWith e sig b (k+1)
            let o := obsWith e sig b k
            UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
              Stop w e sig b (k+1) y → Here w e sig b (k+1) y →
              Device w e sig b (k+1) y → RunService.Registration e sig b (k+1) y →
              S w e sig b (k+1) y) :
    Move S w e sig b k x ∨ UserRun.Remaining i e (raiseSignal (sig k) x) := by
  apply (src.registeredStep p reg).imp_left
  rintro ⟨step,each⟩
  refine ⟨step.checked.replay,step.advance (I := Focus S) ?_⟩
  intro y o tr
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  obtain ⟨log,cut,device,after⟩ := each tr.edge
  have here := hereNext p tr.edge log.run log.control cut
  exact .stopped (next tr log cut here device after) cut

end Kernel.Proofs.Direct.Assembly
