import Kernel.Proofs.UserFaultReturn
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.EgressRunRegisterTrap
import Kernel.Proofs.RunServiceMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Marked DriverWord CpuDma)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.TrapLanding (UserStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l head : Nat}
  {base b c d : PlatformState} {t : BusCpu} {v : Int} {hv : Hardware v} {i : Fin 16}
  {I : Invariant}

theorem FaultExit.driver (h : FaultExit w e sig l i v hv c d) :
    Frame DriverWord c.cpu.external d.cpu.external := by
  obtain ⟨x,arr,run⟩ := h.path
  refine Frame.trans (arr.arrived.frame.mono ?_) (run.run.frame.mono ?_)
  · intro p hp
    have := hp.range
    refine ⟨hp.input,?_⟩
    unfold Window
    omega
  · intro p hp
    have := hp.range
    refine ⟨.inl hp.input,?_⟩
    unfold Window
    omega

theorem AtScheduler.driver (h : AtScheduler w e sig l c d) :
    Frame DriverWord c.cpu.external d.cpu.external :=
  h.run.frame.mono fun _ hp => .inl hp.input

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
