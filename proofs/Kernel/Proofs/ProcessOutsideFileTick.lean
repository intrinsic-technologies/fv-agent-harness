import Kernel.Proofs.ProcessOutsideFrames
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {k j t : Nat} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem tableSplit {p : Addr} (hp : FsRun.TableBytes p) :
    FsRun.Metadata p ∨ Registry.fileBytes p := by
  rcases hp with h | slot | ⟨r,file⟩ | ⟨q,pipe⟩
  · exact .inl h
  · exact .inr (.inl slot)
  · unfold Window at file
    exact .inr (.inr ⟨by omega,by omega⟩)
  unfold Window at pipe
  exact .inr (.inr ⟨by omega,by omega⟩)

theorem fileTickOfPid (hw : valid w) (pid : PidStep w e sig k a c o)
    (metaBytes : Frame FsRun.Metadata a.cpu.external c.cpu.external) : FileTick k a c o := by
  refine ⟨?_,?_,ProcessFiles.dispatchPool hw pid.dispatch⟩
  · rcases pid.dispatch with debug | step
    · exact (SlotModel.TrapLanding.Debug.Physical.priv debug).1
    exact step.priv.1
  intro p hp
  exact (tableSplit hp).elim (metaBytes p) (pid.files p)

omit [Kernel.Proofs.NetworkConfig] in
theorem inodeTick (h : FileTick k a c o) : InodeTick k a c o :=
  ⟨h.1,h.2.1.mono fun _ hp => .inl hp,h.2.2⟩

theorem ofInodePlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (lt : j < t)
    (plan : Resume.PrefixPlan e sig InodeTick (j+1) (traceWith e sig b (j+1))
      (Assembly.Slice.AnswerStop w e sig b j i)) : Cut w e sig b j i t :=
  fromPlan ent lt plan (Preserves.of_step fun _ h => metadata h.2.1) (fun _ stop => .answer stop)

theorem ofFilePlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (lt : j < t)
    (plan : Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Assembly.Slice.AnswerStop w e sig b j i)) : Cut w e sig b j i t :=
  ofInodePlan ent lt (plan.map fun _ _ _ _ _ h => inodeTick h)

end Kernel.Proofs.Direct.ProcessOutside
