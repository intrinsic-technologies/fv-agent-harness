import Kernel.Proofs.FamilyExecCut
import Kernel.Proofs.ProcessRunPendingLive
import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.ProcRecoveryLoadPublic
import Kernel.Proofs.RoleLoaderUnmap
import Kernel.Proofs.FsRecoveryCloseRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm)
open SlotModel.FaultDispatch (SurvivorBytes)
open SlotModel.NetRun.Denial (PendingKept LiveKept)
open Assembly.Slice (ExecFreshReady PeerImage PeerStatus)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {k l j : Nat} {i v : Fin 16} {ip : Addr} {m n r : Ram} {x y : View} {p : Addr}

def ExecSurvivors (i : Fin 16) (m n : Ram) : Prop :=
  ∀ v, v ≠ i → Frame (SurvivorBytes v) m n

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecSurvivors.trans (h : ExecSurvivors i m n) (f : ExecSurvivors i n r) :
    ExecSurvivors i m r :=
  fun v ne => (h v ne).trans (f v ne)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecSurvivors.state (h : ExecSurvivors i m n) (ne : v ≠ i) :
    Schedule.stateWord n v = Schedule.stateWord m v :=
  Orphan.identity_state (t := v) ((h v ne).mono fun _ hp => .inr hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecSurvivors.pendingKept (h : ExecSurvivors i m n) : PendingKept i m n :=
  fun v ne _ d => d.survivor (h v ne)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecSurvivors.ofInputs (fr : Frame Inputs m n) : ExecSurvivors i m n :=
  fun _ _ => fr.mono fun _ hp => hp.outside.1

theorem CommitEntry.survivors (h : CommitEntry w e sig b k i ip l a) :
    ExecSurvivors i (traceWith e sig b k).cpu.external a.cpu.external := by
  intro v ne
  apply h.frame.mono
  intro p hp
  have apart : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have win := hp.bounds
  unfold Window at win
  refine ⟨hp.outside.1,?_,execScratch_away.records p (by omega) (by omega)⟩
  unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
  rw [Direct.Schedule.procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecSurvivors.close {s bp r14 bx : Addr} {words : Nat}
    (h : FsRecovery.Close.Result m true s bp r14 bx i words n) (st : FsRecovery.Close.Room s 72) :
    ExecSurvivors i m n := by
  intro v _
  apply (h.proc st).mono
  intro p hp
  have win := hp.bounds
  unfold Window at win
  exact ⟨v,by unfold Window; omega⟩

theorem CommitEntry.others (h : CommitEntry w e sig b k i ip l a)
    (fr : ExecSurvivors i a.cpu.external c.cpu.external)
    (v : Fin 16) (ne : v ≠ i) (live : Transport.live lm c v) :
    PeerImage c.cpu.external v ∧ PeerStatus c.cpu.external v := by
  have prior : Transport.live lm a v := by
    apply (Orphan.frame_live (c := a) (.refl _) v).mpr
    have eq := Orphan.identity_state (t := v) ((fr v ne).mono fun _ hp => .inr hp)
    rw [← eq]
    exact (Orphan.frame_live (c := c) (.refl _) v).mp live
  obtain ⟨image,status⟩ := h.peers.peer v ne prior
  exact ⟨SurvivorBytes.image (fr v ne) image,SurvivorBytes.status (fr v ne) status⟩

structure ExecFreshVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (c : PlatformState) : Prop
    extends ExecFreshReady w e sig b i j c where
  survivors : ExecSurvivors i (traceWith e sig b k).cpu.external c.cpu.external

theorem CommitEntry.freshVisit (h : CommitEntry w e sig b k i ip l a)
    (fr : ExecSurvivors i a.cpu.external c.cpu.external) (fresh : ExecFreshReady w e sig b i j c) :
    ExecFreshVisit w e sig b k i j c :=
  ⟨fresh,h.survivors.trans fr⟩

theorem ExecFreshVisit.pendingKept (h : ExecFreshVisit w e sig b k i j c) :
    PendingKept i (traceWith e sig b k).cpu.external c.cpu.external :=
  h.survivors.pendingKept

theorem ExecFreshVisit.stateKept (h : ExecFreshVisit w e sig b k i j c) (ne : v ≠ i) :
    Schedule.stateWord c.cpu.external v = Schedule.stateWord (traceWith e sig b k).cpu.external v :=
  h.survivors.state ne

theorem ExecFreshVisit.liveKept (h : ExecFreshVisit w e sig b k i j c) :
    LiveKept i (traceWith e sig b k).cpu.external c.cpu.external :=
  fun v ne run d => ⟨(h.stateKept ne).trans run,h.pendingKept v ne run d⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
