import Kernel.Proofs.ProcessOutScheduleInstallKernel
import Kernel.Proofs.ProcessOutScheduleTrapRestore
import Kernel.Proofs.ProcessOutScheduleInstallSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {k n t : Nat} {o : StepObs}
  {R : Relation} {P : Check} {Q : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem lowOutside {p : Addr} (hw : valid w) (hp : Window 0x20d000 8 p) :
    SlotModel.NanoTime.outside w p := by
  refine ⟨Inputs.stable hw (FsRun.Records.input (FsRun.TableBytes.records (.inl (.inl hp)))),?_⟩
  intro ws
  have bound := SlotModel.Workspace.bounds ws
  unfold Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem position {m d : Ram} (files : Frame Registry.fileBytes m d) (high : Frame High m d)
    (low : Frame (Window 0x20d000 8) m d) (pool : Frame c6iMetalLayout.ramfsPool.contains m d) :
    Frame PositionBytes m d := by
  rintro p ((((small | large) | fd | ⟨j,file⟩ | ⟨q,pipe⟩) | pos) | data)
  · exact low p small
  · exact high p large
  · exact files p (.inl fd)
  · unfold Window at file
    exact files p (.inr (by omega))
  · unfold Window at pipe
    exact files p (.inr (by omega))
  · exact files p (.inr (by omega))
  exact pool p data

theorem Tick.position (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (step : Tick e sig (Schedule.ChangeDetail w e sig i) k x y o) :
    Frame PositionBytes x.cpu.external y.cpu.external := by
  have out := step.1.1.1.outside env
  exact Install.position step.1.1.2.files step.2
    (out.mono fun _ hp => lowOutside hw hp) (out.mono fun _ hp => ProcessFiles.poolOutside hw hp)

theorem TrapStep.position (hw : valid w) (step : TrapStep w e sig i k x y o) :
    Frame PositionBytes x.cpu.external y.cpu.external := by
  rcases step with ⟨hit,high⟩ | sw
  · have files : Frame Registry.fileBytes x.cpu.external y.cpu.external :=
      hit.1.2.1.mono fun _ hp => .inr hp
    rcases hit.1.1 with ⟨d,_⟩ | ⟨q,_⟩
    · exact Install.position files high (d.outside.mono fun _ hp => lowOutside hw hp)
        (d.outside.mono fun _ hp => ProcessFiles.poolOutside hw hp)
    refine Install.position files high (q.outside.mono ?_) (trapPool hw q)
    intro p hp
    have low := lowOutside hw hp
    refine ⟨low.1,?_⟩
    rintro (ws | ist)
    · exact low.2 ws
    unfold SlotModel.Trap.Ist at ist
    unfold Window at hp
    omega
  exact positionStable hw sw.stable

theorem progress (rules : RowRelation R) (plan : Resume.PlanCost e sig P n k x Q)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (start : x.cpu.CPL = 0) (le : k ≤ t)
    (ending : ∀ {j a c r}, P j a c r → c.cpu.CPL = 0)
    (step : ∀ {j}, P j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j) → R (traceWith e sig b) j (j+1)) :
    (R (traceWith e sig b) k t ∧ (traceWith e sig b t).cpu.CPL = 0) ∨
      ∃ l y, k + n ≤ l ∧ l < t ∧ R (traceWith e sig b) k l ∧
        Span e sig P k x l y ∧ traceWith e sig b l = y ∧ Q l y := by
  have cut {l y} (path : Span e sig P k x l y) :
      R (traceWith e sig b) k l ∧ (traceWith e sig b l).cpu.CPL = 0 := by
    obtain ⟨_,atL,ticks⟩ := path.traced actual cov
    refine ⟨?_,atL.symm ▸ path.fold (fun _ c => c.cpu.CPL = 0) start
      (fun _ _ _ _ _ _ hit => ending hit)⟩
    have lo := path.fold (fun r _ => k ≤ r) (Nat.le_refl _)
      (fun _ _ _ _ prev _ _ => Nat.le.step prev)
    suffices ∀ r, k ≤ r → r ≤ l → R (traceWith e sig b) k r from this l lo (Nat.le_refl _)
    intro r hr
    induction hr with
    | refl => exact fun _ => rules.refl _ _
    | @step j hj ih =>
      intro hi
      exact rules.trans hj (Nat.le_succ _) (ih (Nat.le_of_succ_le hi)) (step (ticks j hj hi))
  rcases plan.history.toPrefix t le with ⟨l,y,path,hi,_,lo,out⟩ | ⟨y,path⟩
  · rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact .inl (cut path)
    exact .inr ⟨l,y,lo,lt,(cut path).1,path,(path.traced actual cov).2.1,out⟩
  exact .inl (cut path)

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
