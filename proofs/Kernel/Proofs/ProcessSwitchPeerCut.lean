import Kernel.Proofs.ProcessSwitchFreshCuts
import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (ParkedBytes stateWord)
open SlotModel.ProcessRun.Orphan (frame_live)
open Assembly.Slice (PeerStatus PeerFrame)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i v : Fin 16} {ip sp result : Addr}
  {j k q l : Nat} {status : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem WaitingFresh.issueFrame (old : WaitingFresh i ip sp a x)
    (fr : Frame (IssueBytes i) x.cpu.external y.cpu.external)
    (peer : PeerStatus y.cpu.external i)
    (mem : Frame (UserState.Reads i) x.cpu.external y.cpu.external) :
    WaitingFresh i ip sp a y := by
  have parked := fr.mono (Q := ParkedBytes i) fun _ hp => .inr hp
  have mode := (parked.load (n := 32) (ParkedBytes.mode i)).trans old.context.mode
  cases peer with
  | saved _ reply => exact absurd (reply.mode.symm.trans mode) (by decide)
  | blocked _ reply _ => exact absurd (reply.mode.symm.trans mode) (by decide)
  | @fresh pc stack run ctx _ _ =>
    have eq (u : Nat) (hu : u < 22) :
        RoleLoader.initialWord ip sp u = RoleLoader.initialWord pc stack u := by
      have inside : Inside (IssueBytes i) (RoleLoader.cell i u) 8 := by
        have := RoleLoader.proc_nat i
        unfold Inside
        rw [RoleLoader.cell_nat (j := u) i (by omega)]
        refine ⟨by omega,by omega,fun p lo hi => .inl ?_⟩
        unfold SlotModel.SysTransition.SavedFrame Window
        rw [Schedule.procTF_nat]
        omega
      exact (old.context.words u hu).symm.trans
        ((fr.load (n := 64) inside).symm.trans (ctx.words u hu))
    have ei : ip = pc := eq 17 (by decide)
    have es : sp = stack := eq 20 (by decide)
    subst pc stack
    exact ⟨ctx,run,old.reads.trans mem⟩

theorem beforeReads {P : PlatformState → Prop} (keep : RetainsReads w e sig b i P)
    (entry : PhysicalEntry LiveQueueVisits w e sig b k v) (ne : i ≠ v)
    (old : P (traceWith e sig b (k+1))) : P (traceWith e sig b k) := by
  have fr := PeerFrame.user entry.src.user (.snoc (.zero _ _) entry.tr.edge entry.log) ne
  exact keep.peer old ⟨fun p hp => (fr.held p hp).symm,fun p hp => (fr.image p hp).symm,
    fun off h => (fr.control off h).symm⟩ fun p hp => (entry.log.peerReads ne p hp).symm

theorem ImageCuts.fresh (cuts : ImageCuts) : FreshCuts := by
  intro w e sig b k l j i v ip sp boot first cov vis small nz kj jl ne site held
  have sim := ProcessBoundary.replay (sig := sig) boot
  have covered := sim.covered.mpr cov
  have first' : Kernel.Spec.Guarantees.FirstUser (Kernel.Spec.Execution.traceWith e sig b) k := by
    refine ⟨by rw [sim.state (covered.mono (by omega : k ≤ l))]; exact first.1,?_⟩
    intro d dk prior
    rw [sim.state (covered.mono (by omega : d ≤ l))] at prior
    exact first.2 d dk prior
  have user : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) l i := by
    unfold ProcessView.User
    rw [sim.state covered]
    exact vis.1
  have alive := (initialLive boot first' covered user small).2
  obtain ⟨t,jt,tl,approach,fr,mem,_,_⟩ :=
    cuts site ne jl cov vis.1.1 fun m jm ml => alive m (Nat.le_trans kj jm) ml
  have old := beforeReads retainedFresh site.1 ne held
  refine ⟨t,_,jt,tl,old.issueFrame fr ?_ mem,approach⟩
  obtain ⟨_,_,facts,_⟩ := approach
  exact (facts.peers i (alive t (by omega) tl)).2

theorem ImageCuts.waitingVisit {t : Nat} (cuts : ImageCuts)
    (boot : Booted pin w e b) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (kind : status = 1 ∨ status = 2) (jt : j < t) (tl : t < l) (ne : i ≠ v)
    (site : KernelVisit w e sig b t v)
    (held : Waiting w e sig b j i ip result status q (traceWith e sig b (t+1))) :
    PeerCut w e sig b (Waiting w e sig b j i ip result status q) t l := by
  have old := beforeReads (retainedWaiting kind) site.1 ne held
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨r,tr,rl,out,fr,mem,_,_⟩ := cuts site ne tl
    ((ProcessBoundary.replay (sig := sig) boot).covered.mp cov) user
    fun m tm ml => nextLive boot cov next m (by omega) ml
  exact ⟨r,_,tr,rl,⟨old.saved.frame fr, old.reads.trans mem⟩,out⟩

theorem freshVisitsOfImages (cuts : ImageCuts) : ProcessLaunch.FreshVisits :=
  freshVisitsOfCuts cuts.fresh

end Kernel.Proofs.Direct.ProcessSwitch
