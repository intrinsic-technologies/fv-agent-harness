import Kernel.Proofs.RunGuardRecurringRejectCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SysTransition (kernelCode)
open SlotModel (KernelState)
open SlotModel.FaultDispatch (CleanupStep)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k t cost : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem rejectTrapCode (s : SlotModel.Trap.Checked w e sig k x y o)
    (old : kernelCode x.cpu.CS) : kernelCode y.cpu.CS := by
  rcases s with p | ⟨_,r⟩
  · cases p with
    | enter q => exact .inl (congrArg (·.CS) q.enter.cpu)
    | @leave mode _ _ _ _ _ _ q =>
      left
      rw [q.leave.cpu]
      cases mode <;> rfl
  rw [r.cacheEq.1]
  exact old

theorem rejectCleanupCode (s : CleanupStep w e sig k x y o)
    (old : kernelCode x.cpu.CS) : kernelCode y.cpu.CS := by
  have keep : fixedPart y.cpu = fixedPart (raiseSignal (sig k) x).cpu → kernelCode y.cpu.CS := by
    intro eq
    have raised : (raiseSignal (sig k) x).cpu.CS = x.cpu.CS := by
      rcases sig k with _ | (_ | _) <;> rfl
    rw [show y.cpu.CS = (raiseSignal (sig k) x).cpu.CS from congrArg (·.CS) eq,raised]
    exact old
  rcases s with event | (step | sw)
  · cases event with
    | trap q => exact rejectTrapCode q old
    | write q => exact keep q.fixed
    | kernel q =>
      rcases q with p | ⟨_,r⟩
      · cases p with
        | enter q => exact .inl (congrArg (·.CS)
            (SlotModel.stepCpu q.trip.enter (RunNmi.uniform_enter q.prepared).1))
        | leave q => exact .inl q.cs
      exact keep r.fixed
  · exact rejectTrapCode step old
  rw [sw.cs]
  exact old

theorem RejectedOrphan.kernel (h : RejectedOrphan w e sig b i ret k x cost t z) :
    KernelState z := by
  obtain ⟨_,_,_,_,ex,_,_,path,_,out,_⟩ := h.history
  exact ⟨path.fold (fun _ a => kernelCode a.cpu.CS) ex.selected.kernel.cs
      (fun _ _ _ _ prev _ step => rejectCleanupCode step prev),
    out.caches.ss ex.selected.kernel.ss,out.data.segments ex.selected.kernel.data⟩

end Kernel.Proofs.Direct.RunGuardCold
