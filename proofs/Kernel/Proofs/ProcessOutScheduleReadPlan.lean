import Kernel.Proofs.ProcessOutScheduleReadKeep
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessRingsBodyCode
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.HighCopyPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {k : Nat} {C : Prop} {o : StepObs} {i : Fin 16}

theorem pool (hw : valid w) (step : SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have miss : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outer := ProcessFiles.poolOutside hw hp
    have log := step.journal mem outer.2 outer.1.1
    have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 log.2.1
    have hi : p.toNat < 47 * 2^30 := hp.2
    exact (Nat.not_lt_of_ge lo) hi
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays miss
  exact fr.trans (device_frame_on step.edge ret step.dma (trap_bar step)
    (Direct.HighCopy.PoolBacked.off_nic hw))

theorem frame (hw : valid w) (step : SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig k a c o)
    (avoid : StoresAvoid (NonRow Keep) e sig k a) : KeptTick Fields k a c o := by
  refine ⟨step.priv.1,?_,pool hw step⟩
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := Fields) step.replays
    (fun p v mem hp => avoid p v mem ⟨.inr hp,fun hit => by
      have f := fieldsRange hp
      have r := BootRows.bounds hit
      omega⟩)
  refine fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) ?_)
  intro p hp
  have := fieldsRange hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem tick {j : Nat} {start : PlatformState} (hw : valid w)
    (hit : ReadRowCheck C Keep (SlotModel.UserCopy.Bulk.slotStores true i)
      w e sig j start k a c o) : Tick w e sig C i k a c o := by
  obtain ⟨⟨secure,⟨⟨⟨⟨avoid,mx⟩,reads⟩,slot⟩,rx⟩⟩,skip⟩ := ReadRowCheck.body hit
  refine ⟨⟨⟨secure,⟨⟨⟨⟨?_,mx⟩,reads⟩,slot⟩,rx⟩⟩,skip⟩,frame hw secure.1 avoid⟩
  exact fun p v mem hp => avoid p v mem ⟨.inl hp.1,hp.2⟩

theorem scalarPlan : ScalarPlan := by
  intro w e sig C a ret s j i he ready seg Ci h st ctx fs arg hret kc
  obtain ⟨n,pos,plan⟩ :=
    Kernel.Proofs.ProcessOutScheduleReads.Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanXKS0
      (sig := sig) (j := j) he ready seg Ci h st ctx fs arg hret kc
  exact ⟨n,pos,plan.map fun _ _ _ _ _ hit => tick (j := j) (start := a) ready.world hit⟩

theorem vectorPlan : VectorPlan := by
  intro w e sig C i t ret j a he h env Ci ready seg fs backing kc
  obtain ⟨n,pos,plan⟩ :=
    Kernel.Proofs.ProcessOutScheduleReads.Kernel.Proofs.Direct.SlotModel.VectorIO.readvTrapPlanS0
      (sig := sig) (j := j) he h env Ci ready seg fs backing kc
  exact ⟨n,pos,plan.map fun _ _ _ _ _ hit => tick (j := j) (start := a) ready.world hit⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
