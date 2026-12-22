import Kernel.Proofs.FamilyExecCommitPending
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.AssemblyQueueAdminLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits PhysicalTick VisitInvariant LiveQueueCut)
open Kernel.Proofs.Direct.EgressRun (TxIndices)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes)
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord)
open Kernel.Proofs.Direct.RunGuardCold (ParkLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {k l : Nat} {i : Fin 16}

theorem execPark (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y)
    (priv : y.cpu.CPL = 0) (run : stateWord y.cpu.external i = 1)
    (roles : Frame RoleBytes (traceWith e sig b k).cpu.external y.cpu.external)
    (peers : ExecSurvivors i (traceWith e sig b k).cpu.external y.cpu.external)
    (fds : ∀ v, v ≠ i → Frame (fdBytes v) (traceWith e sig b k).cpu.external y.cpu.external)
    (filter : Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external y.cpu.external)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l y) :
    ParkLocal (traceWith e sig b) l y := by
  apply entry.localOf path priv ⟨filter,?_,?_⟩ (fun h => h.frame roles)
  · intro wait
    have ne : (0 : Fin 16) ≠ i := by
      rintro rfl
      have two : stateWord y.cpu.external 0 = 2 :=
        (Direct.ProcessRun.field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)
      exact (by decide : (1 : BitVec 32) ≠ 2) (run.symm.trans two)
    refine ⟨peers.state ne,(peers 0 ne).mono ?_⟩
    intro p hp
    exact .inl (.inl (.inl hp))
  · obtain ⟨dev,_⟩ := entry.src.user.system.device.transition entry.here.boot entry.tr entry.src.registered
    have code : ∀ u : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr u) := by decide
    have same := MacLog.flag_frame (m := (traceWith e sig b k).cpu.external)
      (r := (traceWith e sig b (k+1)).cpu.external) (fun u => entry.log.frame _ (.inl (code u)))
    exact fun up off => up (RunService.GuardedCpu.offlineSpan guarded dev.scheduled.dma (same.trans off))
  · intro before v dead d
    have ne : v ≠ i := by
      rintro rfl
      change stateWord y.cpu.external v = 0 ∨ stateWord y.cpu.external v = 3 at dead
      rw [run] at dead
      exact (by decide : ¬ ((1 : BitVec 32) = 0 ∨ (1 : BitVec 32) = 3)) dead
    rw [← FsRecovery.entry_number,same_entry (fds v ne) d,FsRecovery.entry_number]
    exact before v (by rw [← (SlotModel.Kill.role_words roles v).1]; exact dead) d

theorem execLiveQueue (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l y)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (fr : Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ TxIndices p)
      (traceWith e sig b k).cpu.external y.cpu.external) :
    LiveQueueCut e sig b l y := by
  obtain ⟨dev,_⟩ := entry.src.user.system.device.transition entry.here.boot entry.tr entry.src.registered
  apply (src.entry entry).guarded entry.here.boot dev.scheduled guarded
  · intro p hp
    refine (fr p (.inr (.inl hp))).trans (entry.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold RunService.CounterBytes Window at hp
    omega
  · intro p hp
    refine (fr p (.inr (.inr hp))).trans (entry.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold TxIndices Window at hp
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
