import Kernel.Proofs.ProcessFilesMkdirBirth
import Kernel.Proofs.ProcessFilesMkdirResult
import Kernel.Proofs.ProcessFilesReadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open SlotModel.FsRun.Resolve (CallTickS)
open ProcessView.Files (Applied Delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr} {o : StepObs}

theorem pathPool (hw : valid w) (one : CallTickS w e sig t c d o) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external := by
  rcases one with cp | walk
  · have step := cp.1.1.1.1
    have avoid : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig t c := by
      intro p v mem hp
      have outside := poolOutside hw hp
      exact step.trace.journal mem outside.2 outside.1.1
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
    exact fr.trans (device_frame_on step.edge ret step.trace.dma
      (SlotModel.SysTransition.trace_bar step.trace) (HighCopy.PoolBacked.off_nic hw))
  exact (SlotModel.ClockRow.checkedOutside
    (SlotModel.FsRun.Resolve.walkKept walk).1.kernel).mono fun _ hp => poolOutside hw hp

theorem MkdirAt.changes (out : MkdirAt w e sig b j i ip t c) (hw : valid w) :
    Birth (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,h,arrived,path,result⟩ := out
  refine ⟨(mkdirBirth result).before (arrived.scalar.tables.mono ?_),
    arrived.pool.trans ?_⟩
  · intro p hp
    exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)
  exact path.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (pathPool hw hit.1)

theorem mkdirDelta (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 12)
    (app : Applied (traceWith e sig b) j t) :
    Delta (traceWith e sig b j) (traceWith e sig b t) i := by
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2.delta
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  rw [pre] at nr cap
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := mkdirResult ent issued nr cap app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [pre,sim.state cov]
  obtain ⟨birth,pool⟩ := ans.changes hb.1
  exact birth.delta (by rw [nr]; decide) ent.src.resources.tables.boot.fs
    ((ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))).trans pool)

end Kernel.Proofs.Direct.ProcessFiles
