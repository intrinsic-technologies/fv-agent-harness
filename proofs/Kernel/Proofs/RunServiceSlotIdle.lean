import Kernel.Proofs.RunServiceSlot
import Kernel.Proofs.DmaRunMarkers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k h : Nat} {o : StepObs}
  {live : List RxCompletion} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Preserves.slotTraceIdle (trace : SlotModel.HighCert.Trace D J w e sig k x y o)
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (reg : ∀ p v, J p v → ¬ NicBar.ConfigBytes p)
    (idle : x.nic.dev.ctrl.adminTail = none) : Preserves e sig k x y o := by
  have log : HighCopy.Logged J (storesAt e (raiseSignal (sig k) x)) := fun _ _ => trace.journal
  have empty := trace.quiet.1.2.2
  refine .ofIdle empty ⟨?_,cpu_frame trace.replays ?_⟩ (cpu_frame trace.replays ?_) idle
  · rw [empty]; intro _ hit; contradiction
  · intro p v mem hp
    refine reg p v ?_ hp
    apply log p v mem
    · intro work
      have := work.bounds
      unfold NicBar.ConfigBytes Window at hp
      omega
    · rw [InterruptFrame.inside]
      unfold NicBar.ConfigBytes Window at hp
      omega
  · intro p v mem hp
    exact away p v (log.dma mem (region_dma hp)) hp

theorem Active.slot_policy_ofIdle
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (reg : ∀ p v, J p v → ¬ NicBar.ConfigBytes p)
    (footprint : ∀ p, HighCert.Held D p → DmaRun.InputByte p ∨ ∃ d ∈ live, Held d p) :
    HighCert.Policy e sig (SlotModel.HighCert.Trace D J w e sig) D
      (fun k x => Active e sig b h live k x ∧ x.nic.dev.ctrl.adminTail = none) := by
  rintro i u z obs ⟨active,idle⟩ trace
  have safe := Preserves.slotTraceIdle trace away reg idle
  have policy : HighCert.Policy e sig
      (fun k x y o => Edge e sig k x y o ∧ Preserves e sig k x y o) D
      (Active e sig b h live) := Running.policy (fun step => step) footprint
  obtain ⟨after,fr⟩ := policy active ⟨trace.edge,safe⟩
  refine ⟨⟨after,?_⟩,fr⟩
  obtain ⟨t,bus,_⟩ := retired_iff.mp trace.edge
  have data : ∀ ev ∈ obs.mmioWrites, DmaRun.DataDoor ev := by
    rw [trace.quiet.1.2.2]
    intro _ hit
    contradiction
  have service := DmaRun.acq_edge active.scheduled.dma trace.edge bus.ram data
    (active.targets trace.edge bus safe)
  exact (congrArg (fun d => d.ctrl.adminTail) (service.idle idle).1).trans idle

end Kernel.Proofs.Direct.RunService
