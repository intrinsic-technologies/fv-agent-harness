import Kernel.Proofs.ProcessRingsFilesystem
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.SysTransitionKernelPark
import Kernel.Proofs.FamilyFilesFstatPrepare
import Kernel.Proofs.FamilyFilesStatBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects PassiveAccess
  VisitInvariant)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {k : Nat} {o : StepObs}

theorem outPassive (hw : valid w) (hit : OutStep w e sig i k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  obtain ⟨⟨⟨trace,⟨_,avoid⟩,_,_⟩,_⟩,_⟩ := hit
  have away : SysTransition.StoresAvoid PassiveBytes e sig k a :=
    fun p v mem hp => avoid p v mem (SysTransition.PhysKeep.ofPassive hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame trace.replays away
  refine fr.trans (device_frame_on trace.edge ret trace.trace.dma
    (SysTransition.trace_bar trace.trace) ?_)
  intro p hp
  have := hp.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem outIo (hw : valid w)
    (hit : OutStep w e sig i k (traceWith e sig b k) c o) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (steppedWith e sig b k)) := by
  intro q v mem
  have notNic : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := fun nic => SysTransition.slotStores_nic hw q v
    (hit.1.1.1.trace.journal mem (SlotModel.Workspace.device hw nic)
      fun hn => InterruptFrame.off_nic hw hn nic) nic
  unfold NicMemory at notNic
  rw [nic_addr hw] at notNic
  change ¬ ((0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ q.toNat ∧ q.toNat < 0xa8002000)) at notNic
  change (0x1604000 ≤ q.toNat → q.toNat < 0x1605000 → _) ∧
    (0x1620000 ≤ q.toNat → q.toNat < 0x1630000 → _) ∧
    (0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _)
  exact ⟨fun lo hi => by omega,fun lo hi => by omega,fun lo hi => by omega⟩

theorem outEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : OutStep w e sig i k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (park : StrongParkTick w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (access : PassiveAccess e sig b k) :
    PassiveEffects VisitInvariant w e sig b k := by
  have fr := outPassive hb.1 hit
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inl (.inr hp)
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
  have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
  refine ⟨⟨SysTransition.receiveCopy_of_safe hit.2,access,outIo hb.1 hit,
    (fr.mono fun _ hp => .inr (.inr (.inr hp))),
    (SysTransition.NoRowChange.fileCopy hb.1 hit.1.1.1
      (fun p v mem hp => hit.1.1.2.1.2 p v mem (.inl hp))).actual⟩,clock,roles,pid,?_⟩
  exact Direct.NetRun.DenialVisit.VisitInvariant.ordinary hb edge park.1.2.2.2.2.1 park.1.2.1
    hit.1.1.1.priv.2 roles pid clock

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
