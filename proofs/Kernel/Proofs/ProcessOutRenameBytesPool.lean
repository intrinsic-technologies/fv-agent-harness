import Kernel.Proofs.ProcessOutRenameResolve
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a c : PlatformState} {o : StepObs}

theorem ResolveTick.pool (hw : valid w) (hit : ResolveTick w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  rcases hit.1 with copy | walk
  · have step := copy.1.1.1.1
    have miss : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a :=
      fun p v mem hp => step.trace.journal mem (ProcessFiles.poolOutside hw hp).2
        (ProcessFiles.poolOutside hw hp).1.1
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays miss
    exact fr.trans (device_frame_on step.edge ret step.trace.dma
      (SlotModel.SysTransition.trace_bar step.trace) (Direct.HighCopy.PoolBacked.off_nic hw))
  exact (SlotModel.ClockRow.checkedOutside walk.1.1.kernel).mono fun _ hp =>
    ProcessFiles.poolOutside hw hp

theorem ResolveTick.priv (hit : ResolveTick w e sig k a c o) : a.cpu.CPL = 0 :=
  hit.1.elim (fun copy => copy.1.1.1.1.priv.1) fun walk => walk.1.1.kernel.priv.1

end Kernel.Proofs.Direct.ProcessOutside
