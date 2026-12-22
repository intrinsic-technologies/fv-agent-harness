import Kernel.Proofs.SlotModelTrapPause
import Kernel.Proofs.SlotModelWrites
import Kernel.Proofs.EgressRunRegisterStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b x y : PlatformState} {o : StepObs} {t : BusCpu} {i : Fin 16}

def NicFrame (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x : PlatformState) : Prop :=
  ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external m

namespace NicFrame

omit [Kernel.Proofs.NetworkConfig] in
theorem bus (h : NicFrame w e sig k x) (step : BusStep e (raiseSignal (sig k) x) t) :
    Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external t.external.ram := by
  obtain ⟨m,ret,fr⟩ := h
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact fr

omit [Kernel.Proofs.NetworkConfig] in
theorem user (ret : UserRun.Retired w e sig k x i t) : NicFrame w e sig k x :=
  ⟨_,ret.step.ram,ret.writes.nic⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem empty (log : MacLog.Replays e (raiseSignal (sig k) x))
    (none : storesAt e (raiseSignal (sig k) x) = []) : NicFrame w e sig k x :=
  RunService.cpu_frame log (by rw [none]; intro _ _ mem; contradiction)

omit [Kernel.Proofs.NetworkConfig] in
theorem enter (hw : valid w) (log : MacLog.Replays e (raiseSignal (sig k) x))
    (irq : Resume.Delivery w e sig k x y o) : NicFrame w e sig k x := by
  apply RunService.cpu_frame log
  intro p v mem
  exact InterruptFrame.off_nic hw (perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
    (by decide) (by decide) irq.stores p v mem)

theorem kernel (hw : valid w) (check : SlotModel.KernelChecked w e sig k x y o) :
    NicFrame w e sig k x := by
  have log := check.replays
  rcases check with irq | ⟨_,hit⟩
  · cases irq with
    | enter p => exact enter hw log p.trip.delivery
    | leave p => exact empty log p.trip.restore.stores
  obtain ⟨_,iss,_⟩ := hit.bus
  have fr := iss.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  exact ⟨_,iss.uniform.1.ram,fr.mono fun _ hp => SlotModel.Workspace.device hw hp⟩

theorem trap (hw : valid w) (check : SlotModel.Trap.Checked w e sig k x y o) :
    NicFrame w e sig k x := by
  have log := check.replays
  rcases check with irq | ⟨_,hit⟩
  · cases irq with
    | enter p => exact enter hw log p.trip.delivery
    | leave p => exact empty log p.trip.restore.stores
  obtain ⟨_,iss,_⟩ := hit.bus
  have fr := iss.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  exact ⟨_,iss.uniform.1.ram,fr.mono fun _ hp => SlotModel.Trap.Workspace.device hw hp⟩

end NicFrame
end Kernel.Proofs.Direct.EgressRun
