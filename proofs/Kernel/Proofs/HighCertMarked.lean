import Kernel.Proofs.HighCertRegistered
import Kernel.Proofs.RunServiceMarked
import Kernel.Proofs.HighCertBulkPlan
import Kernel.Proofs.UserCopyRunGuardedLow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
open RunService (CpuDma Marked DriverWord)
open Direct.HighCert (Dma)
open SlotModel.UserCopy.Bulk (slotStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c boot : PlatformState} {i j h : Nat} {o : StepObs}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {m : Ram} {wr : Bool} {u : Fin 16} {va q len s ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem cpu_of_log (replay : MacLog.Replays e (raiseSignal (sig i) b))
    (log : Direct.HighCopy.Logged J (storesAt e (raiseSignal (sig i) b)))
    (away : ∀ p v, J p v → ¬ Dma p) : CpuDma e sig i b :=
  RunService.cpu_frame replay fun p v mem inside => away p v (log.dma mem inside) inside

theorem TrapSecure.cpuDma (step : TrapSecure D J w e sig i b c o)
    (away : ∀ p v, J p v → ¬ Dma p) : CpuDma e sig i b :=
  cpu_of_log step.replays (fun _ _ => step.journal) away

theorem KernelTrace.cpuDma (step : KernelTrace D J w e sig i b c o)
    (away : ∀ p v, J p v → ¬ Dma p) : CpuDma e sig i b :=
  cpu_of_log step.replays (fun _ _ => step.trace.journal) away

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_away (p : Addr) (v : UInt8) (hit : slotStores wr u p v) : ¬ Dma p := by
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds u).1 hit.2.1
  unfold Dma
  omega

end Kernel.Proofs.Direct.SlotModel.HighCert
