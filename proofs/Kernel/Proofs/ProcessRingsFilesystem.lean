import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.SysTransitionKernelPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {o : StepObs} {k : Nat} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem NoRowChange.fileCopy (hw : valid w) (step : HighCert.KernelTrace D J w e sig k a c o)
    (avoid : StoresAvoid ParkKeep e sig k a) : NoRowChange a c := by
  obtain ⟨_,ret,frame⟩ := RunService.cpu_frame step.replays avoid
  have fr : Frame BootRows a.cpu.external c.cpu.external :=
    (frame.trans (device_frame_on step.edge ret step.trace.dma (trace_bar step.trace)
      fun _ hp => hp.nic hw)).mono fun _ hp => BootRows.park hp
  cases step with
  | pause irq => exact .kernel (.inl irq.slot) fr (.inl irq.slot)
  | issue wit =>
    exact .issue wit.ready.toReady wit.clear fr
      (fun q v mem row => avoid q v mem (BootRows.park row))

end Kernel.Proofs.Direct.SlotModel.SysTransition
