import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition (ScheduledAnswer IssuedAt)
open RunGuardCold (AnswerReady)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {j t m l : Nat} {ip result : Addr}

theorem Waiting.answerReady {R : PlatformState → Prop}
    (issued : IssuedAt w e (Checked.Execution.traceWith e sig b) j i ip)
    (answer : ScheduledAnswer w e (Checked.Execution.traceWith e sig b) j i result x)
    (atM : AnswerReady w e sig b R i result m x)
    (read : Frame (UserState.Reads i) (Checked.Execution.traceWith e sig b t).cpu.external
      x.cpu.external) : Waiting w e sig b j i ip result 1 t x :=
  ⟨⟨issued,answer.answer.words,answer.pid i,atM.runnable,atM.peers.mode⟩,read⟩

theorem Returned.unchanged (h : Returned w e sig b j i ip result l y)
    (sim : Refinement.Match e sig b) (le : t ≤ l)
    (read : Frame (UserState.Reads i) (Checked.Execution.traceWith e sig b t).cpu.external
      y.cpu.external) :
    ProcessView.Unchanged i (traceWith e sig b t) (traceWith e sig b l) := by
  have cov := sim.covered.mpr h.covered
  rw [sim.state (cov.mono le),sim.state cov,h.actual]
  exact ProcessSwitch.unchanged (h.user.ready.slot.focus.frame fun p hp => (read p hp).symm) read

omit [Kernel.Proofs.NetworkConfig] in
theorem fileApplied (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b t)
    (app : Applied (Checked.Execution.traceWith e sig b) j t) :
    Applied (traceWith e sig b) j t := by
  refine ⟨app.order,?_,?_,?_⟩
  · intro u lo hi
    rw [sim.state (cov.mono hi)]
    exact app.kernel u lo hi
  · rw [sim.state cov]
    exact app.pc
  intro u lo hi
  rw [sim.state (cov.mono (Nat.le_of_lt hi))]
  exact app.first u lo hi

theorem Returned.files (sim : Refinement.Match e sig b)
    (app : Applied (Checked.Execution.traceWith e sig b) j t) (lt : t < l)
    (h : Returned w e sig b j i ip (Checked.Execution.traceWith e sig b t).cpu.GPR[0] l y)
    (read : Frame (UserState.Reads i) (Checked.Execution.traceWith e sig b t).cpu.external
      y.cpu.external) :
    Applied (traceWith e sig b) j t ∧
      (traceWith e sig b l).cpu.GPR[0] = (traceWith e sig b t).cpu.GPR[0] ∧
      ProcessView.Unchanged i (traceWith e sig b t) (traceWith e sig b l) := by
  have cov := (sim.covered.mpr h.covered).mono (Nat.le_of_lt lt)
  refine ⟨fileApplied sim cov app,?_,h.unchanged sim (Nat.le_of_lt lt) read⟩
  rw [sim.state cov]
  exact (h.registers sim (Nat.lt_trans app.order lt)).2.1

end Kernel.Proofs.Direct.ProcessSwitch
