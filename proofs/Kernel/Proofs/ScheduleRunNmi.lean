import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c : PlatformState} {o : StepObs}

theorem raise_mxcsr (b : PlatformState) (s : Option AsyncSignal) :
    (raiseSignal s b).cpu.MXCSR = b.cpu.MXCSR := by
  rcases s with _ | (_ | _) <;> rfl

variable [Kernel.Proofs.NetworkConfig]

theorem interrupted_mxcsr (h : SlotModel.KernelInterruption w e sig k b c o) :
    c.cpu.MXCSR = b.cpu.MXCSR := by
  cases h with
  | enter p =>
    have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
    exact Eq.trans (congrArg (·.MXCSR) eq) (raise_mxcsr b (sig k))
  | @leave j _ _ _ _ _ p =>
    exact Eq.trans (congrArg (·.MXCSR) p.returnCpu) (raise_mxcsr b (sig (j+1)))

theorem pauses_mxcsr (path : Span e sig (SlotModel.KernelInterruption w e sig) k b j c) :
    c.cpu.MXCSR = b.cpu.MXCSR :=
  path.fold (fun _ a => a.cpu.MXCSR = b.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ step => (interrupted_mxcsr step).trans prev

end Kernel.Proofs.Direct.Schedule
