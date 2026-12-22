import Kernel.Proofs.BootContinuationPlan
import Kernel.Proofs.LoaderBoundaryRegisters
import Kernel.Proofs.RunServiceCpuDma
import Kernel.Proofs.HighCertJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n m : Nat}
  {a b c d model : PlatformState} {o r : StepObs} {t : BusCpu} {eff : Effect}
  {x y : View} {Q R : View → Prop} {J : Addr → UInt8 → Prop}

def DmaTracked (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun i b c o => Tracked J w e sig i b c o ∧ RunService.CpuDma e sig i b ∧
    EgressRun.RegisterStep e sig i b c o

omit [Kernel.Proofs.NetworkConfig] in
theorem Issued.cpuDma (step : Issued e (raiseSignal (sig i) b) t eff) (hw : valid w) :
    RunService.CpuDma e sig i b := by
  have fr := step.frame
  rw [(raised_fields (sig i) b).2.2.2.2.1] at fr
  exact ⟨_,step.uniform.1.ram,fr.mono fun _ hp => Workspace.device hw (.inl hp)⟩

theorem pauseDma (pause : Console.Pause w e sig i b c o) : RunService.CpuDma e sig i b := by
  cases pause with
  | enter _ trip =>
    exact .enter (MacLog.Replays.pushes trip.uniformEnter.1 _ (Nmi.enter_bus _ _))
      trip.trip.delivery
  | leave _ trip =>
    exact .noStores (MacLog.Replays.unchanged trip.uniformLeave.1 rfl) trip.trip.restore.stores

theorem highDma (hw : valid w) (noDma : ∀ p v, J p v → ¬ c6iMetalLayout.nicDma.contains p)
    (h : HighCert.Trace (fun _ => False) J w e sig i b c o) : RunService.CpuDma e sig i b := by
  apply RunService.cpu_frame h.replays
  intro p v mem hp
  exact noDma p v (h.journal mem (Direct.Workspace.device hw (.inl hp))
    (fun hit => InterruptFrame.off_nic hw hit (.inl hp))) hp

end Kernel.Proofs.Direct.LoaderBoundary
