import Kernel.Proofs.DwordCompareWriteSwitch
import Kernel.Proofs.ScheduleRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep Visit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c : PlatformState} {k l t : Nat} {o : StepObs} {ip sp : Addr}

theorem Resources.change (h : Resources a.cpu.external)
    (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (step : Direct.Schedule.ChangeDetail w e sig i k a c o) : Resources c.cpu.external := by
  apply h.frame
  apply (step.outside env).mono
  intro p hp
  rcases hp with low | high
  · refine ⟨Direct.Inputs.stable hw low.records.input,?_⟩
    intro used
    have := low.bounds
    have := used.bounds
    omega
  refine ⟨(highFixed hw high).1,?_⟩
  intro used
  have := used.bounds
  omega

theorem Resources.visitStep (h : Resources a.cpu.external)
    (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (edge : Edge e sig k a c o) (step : VisitStep w e sig i k a c o) :
    Resources c.cpu.external := by
  rcases step with move | fresh
  · exact h.change hw env move
  rcases fresh.checked with kernel | back
  · exact h.kernel hw edge kernel
  exact h.control back.1

theorem Resources.visitSpan (h : Resources a.cpu.external)
    (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (path : Span e sig (VisitStep w e sig i) k a l c) : Resources c.cpu.external :=
  path.fold (fun _ z => Resources z.cpu.external) h
    fun _ _ _ _ old edge step => old.visitStep hw env edge step

theorem Resources.visit (h : Resources a.cpu.external)
    (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (out : Visit w e sig i ip sp k a l c) : Resources c.cpu.external := by
  obtain ⟨j,d,_,_,first,_,last,_⟩ := out
  have middle : Resources d.cpu.external :=
    h.visitSpan (i := i) hw env (first.map fun _ _ _ _ _ step => .inl step)
  exact middle.iret hw (last.map fun _ _ _ _ _ step => step.checked)

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
