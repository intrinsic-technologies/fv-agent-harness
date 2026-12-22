import Kernel.Proofs.FamilyExecCommitSweep
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.ProcessRingsReleaseReplay
import Kernel.Proofs.ProcessRingsReleasePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k : Nat} {o : StepObs} {U : Fin 4 → Prop}

def ExecSweepTickS (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Avoid.Logged (NetRun.DenialVisit.Widen (ReleaseP U)) w e sig k a c o ∧
    SysTransition.ReleaseRows e sig k a c ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧
    (a.cpu.RIP = KernelLinkMap.pinned.execCloexecPc → regRdi a.cpu = entryAddr i) ∧
    ∀ p, UsedAt a.cpu.external p → Frame (BootRow p) a.cpu.external c.cpu.external

theorem ExecSweepTickS.usedRows (h : ExecSweepTickS i U w e sig k a c o) (p : Fin 4)
    (used : UsedAt a.cpu.external p) : Frame (BootRow p) a.cpu.external c.cpu.external :=
  h.2.2.2.2 p used

theorem ExecSweepTickS.ofPush (log : Avoid.Logged FsRecovery.Close.Reap.ReleaseAll w e sig k a c o)
    (miss : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (entry : a.cpu.RIP = KernelLinkMap.pinned.execCloexecPc → regRdi a.cpu = entryAddr i) :
    ExecSweepTickS i U w e sig k a c o := by
  refine ⟨log.mono fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp,?_,miss,entry,
    fun p _ => log.frame.mono fun q row => FsRecovery.Close.Reap.Live.allRows q ⟨p,row⟩⟩
  rintro b rfl rfl
  exact SysTransition.RowsAt.ofLogged log FsRecovery.Close.Reap.Live.allRows

theorem ExecSweepTickS.ofRelease
    (step : ProcessRings.Release.Step (FsRecovery.Close.Reap.ReleaseP U) w e sig k a c o) :
    ExecSweepTickS i U w e sig k a c o :=
  ⟨step.1.1.1,step.2.1,step.1.2,(fun pc => (step.1.1.2 pc).elim),step.2.2⟩

theorem ExecSweepTickS.old (h : ExecSweepTickS i U w e sig k a c o) :
    ExecSweepTick i U w e sig k a c o :=
  ⟨h.1.mono fun _ hp => .inl hp,h.2.2.2.1⟩

theorem ExecSweepTickS.checks (hw : valid w) (h : ExecSweepTickS i U w e sig k a c o) :
    Assembly.Slice.StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o :=
  ⟨h.1.strong b,⟨.kernel h.1.kernel,.kernel hw h.1.kernel,h.1.kernel.replays,
    (RunMac.Skip.ofWindows h.1.safe).flag⟩⟩

theorem ExecSweepTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecSweepTickS i U w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    NetRun.DenialVisit.PassiveEffects NetRun.DenialVisit.VisitInvariant w e sig b k := by
  obtain ⟨strong,cpu⟩ := hit.checks (b := b) hb.1
  have chk := hit.1.kernel
  have fr := hit.1.frame
  have access : NetRun.DenialVisit.PassiveAccess e sig b k :=
    .inr (.inr ⟨NetRun.kernel_gap cpu.priv,fun _ => (NetRun.kernel_guard hb rfl edge chk).1⟩)
  have roles := fr.mono NetRun.DenialVisit.Widen.roles
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
  have clock : Frame SlotModel.NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  refine ⟨NetRun.DenialVisit.PassiveSite.kernel hb edge chk hit.2.2.1 access
    (fr.mono fun _ hp => .inr (.inr (.inr (.inr hp)))) (hit.2.1 b rfl rfl),clock,roles,pid,?_⟩
  exact NetRun.DenialVisit.VisitInvariant.ordinary hb edge cpu strong.1.2 chk.priv.2 roles pid clock

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

reap_release Kernel.Proofs.Direct.SlotModel.FsRecovery.Close for
  clearExecAvoid callPutExec loopPutExec releaseCellExec cellExec nextCellExec sweepExec

release_rows Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap for
  loopPutExec releaseCellExec cellExec nextCellExec sweepExec

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap
