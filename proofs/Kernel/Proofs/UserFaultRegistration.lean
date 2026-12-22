import Kernel.Proofs.UserFaultAssemblyPlan
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.UserFaultMarked
import Kernel.Proofs.UserFaultCleanupService
import Kernel.Proofs.RunServiceDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.RunService (QuietCpu DriverWord Marked Registration)
open Kernel.Proofs.Direct.SlotModel.TrapLanding (GuardedUser UserStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j l head : Nat}
  {base x y c d : PlatformState} {o : StepObs} {i : Fin 16} {v : Int} {hv : Hardware v}

theorem CleanupStep.quietCpu (h : CleanupStep w e sig k c d o) :
    QuietCpu e sig k c d o :=
  ⟨h.priv.1,h.live.quiet.2.2,h.cpuDma,h.registerStep⟩

theorem CleanupStep.registration (path : Span e sig (CleanupStep w e sig) k c l d)
    (old : Registration e sig base k c) (boot : Booted pin w e base) :
    Registration e sig base l d :=
  old.through boot path fun h => h.quietCpu

theorem landingQuiet (h : UserStep w e sig k c d o) : QuietCpu e sig k c d o :=
  ⟨h.priv.1,h.live.quiet.2.2,.userTrap h,.landing h⟩

namespace AtProc
variable (h : AtProc w e sig k x y i v hv l d)
include h

theorem guarded : Span e sig (GuardedUser w e sig) (k+1) y l d := by
  obtain ⟨_,_,stub,_,tail,_⟩ := h.trace
  exact (stub.map (Q := GuardedUser w e sig) fun _ _ _ _ _ hit => hit.1.1).trans
    (tail.map fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2.1⟩)

theorem driver : Frame DriverWord y.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,arr,_,exit⟩ := h.trace
  refine Frame.trans (arr.arrived.frame.mono ?_) (exit.run.frame.mono ?_)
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

end AtProc

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
