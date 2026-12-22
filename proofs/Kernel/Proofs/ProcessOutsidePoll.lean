import Kernel.Proofs.ProcessOutsidePollKeep
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.FamilyVectorsPollAccess
import Kernel.Proofs.ProcessSwitchDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Borrow.Poll (pollJ)
open SlotModel.SysTransition
open SlotModel.SysSeek (ReadByte)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {o : StepObs} {k : Nat} {i : Fin 16}

theorem code (hw : valid w)
    (sec : SlotModel.HighCert.TrapSecure (fun _ => False) (pollJ i) w e sig k a c o)
    (avoid : StoresAvoid ReadByte e sig k a) : KeptTick ReadByte k a c o := by
  refine ⟨sec.priv.1,?_,?_⟩
  · obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays avoid
    refine fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec) ?_)
    intro p hp
    have := Wait.records hp
    unfold FsRun.Records at this
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
    omega
  have miss : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outside := ProcessFiles.poolOutside hw hp
    rcases sec.journal mem outside.2 outside.1.1 with ws | slot
    · exact outside.2 ws
    have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 slot.2.1
    have hi : p.toNat < 47 * 2^30 := hp.2
    exact (Nat.not_lt_of_ge lo) hi
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  exact fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec)
    (Direct.HighCopy.PoolBacked.off_nic hw))

theorem sample (hw : valid w) (hit : SlotModel.NetRun.Ready.PhaseEdge w e sig k a c o) :
    KeptTick ReadByte k a c o := by
  have fr := phase_stable hit
  exact ⟨hit.priv.1,fr.mono (fun _ hp => Inputs.stable hw (ReadByte.input hp)),
    fr.mono fun _ hp => (ProcessFiles.poolOutside hw hp).1⟩

theorem service (hw : valid w)
    (hit : Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.SlotModel.SysTransition.PollEdgeXZ
      (pollJ i) w e sig k a c o) : KeptTick ReadByte k a c o := by
  rcases hit with guard | plain | phase
  · exact code hw guard.1.1.1 fun p v mem hp => guard.1.2.1.1.1 p v mem (.inr (.inl (.inr hp)))
  · exact code hw plain.1.1.1 fun p v mem hp => plain.1.2.1.1 p v mem (.inr (.inl (.inr hp)))
  exact sample hw phase.1

theorem other (hw : valid w)
    (hit : Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.SlotModel.SysTransition.PollEdgeS
      (pollJ i) w e sig k a c o) : KeptTick ReadByte k a c o := by
  rcases hit with guard | phase
  · exact code hw guard.1.1.1 fun p v mem hp => guard.1.2.1.1.1.1 p v mem (.inr (.inr hp))
  exact sample hw phase.1

theorem pollFrames : PollFrames := by
  intro w e sig b u ret idle first n flag k x j a h nr
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ :=
      Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollStrongZeroXZR h nr zero nz
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ hit => service h.facts.boot.1 hit.2).weaken fun out => out.1⟩
  obtain ⟨m,pos,plan⟩ :=
    Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollStrongSlotSR h nr zero nz
  exact ⟨m,pos,(plan.map fun _ _ _ _ _ hit => other h.facts.boot.1 hit.2).weaken fun out => out.1⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll
