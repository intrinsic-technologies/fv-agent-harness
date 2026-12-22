import Kernel.Proofs.ProcessFilesForkComplete
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessForkResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p : Fin 16} {j t : Nat}

theorem forkApplied (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) p j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 22)
    (copy : Copyable (traceWith e sig b j).cpu.external)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) p j t := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := forkResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  obtain ⟨value,rest⟩ := ans.valuePool ent (by rw [← pre]; exact copy)
  have first : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have pool := first.trans rest
  have fs := ent.src.resources.tables.boot.fs
  rw [← pre,← sim.state cov] at value pool
  rw [← pre] at fs
  exact ForkValue.effect value nr fs pool

end Kernel.Proofs.Direct.ProcessFiles
