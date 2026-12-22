import Kernel.Proofs.BlockedOriginAdvanceSpec
import Kernel.Proofs.BlockedOriginScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open SlotModel.Schedule (roundSlot retrySp stateWord ParkedBytes HeldBytes WakeOutside
  retryWrite wake_outside)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {d t m r l first n : Nat} {idle flag : Bool}
  {u : Option Slot} {ret : Addr} {i : Slot}

theorem silentCarries : SilentCarries := by
  intro w e sig b k x l y old le inside keep quiet
  apply old.carry
  intro i blocked
  have live := (SlotModel.ProcessRun.Orphan.frame_live (c := y) (.refl _) i).mpr
    (.inr blocked.1)
  obtain ⟨words,reads⟩ := keep i live
  refine ⟨blocked.prior words,le,fun v lo hi hit => inside v lo hi hit.1,words,fun _ => reads,?_⟩
  intro j ip pending k p wr first issue v lo hi xs
  exact quiet v lo hi k p wr xs first

private theorem originBefore (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y) (block : stateWord y.cpu.external i = 2) :
    stateWord x.cpu.external i = 2 := by
  have outside : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  rw [← ParkOutside.state outside i]
  rcases out.state i with same | ⟨_,_,zero⟩
  · exact same.symm.trans block
  exact absurd (zero.symm.trans block) (by decide)

private theorem scalarNumber {j : Nat} {ip : Addr} {k : Nat} {p : Rings.Pipe} {wr : Bool}
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (pending : Sleeping w e sig b i j ip d x)
    (issue : ScalarIssue (Execution.traceWith e sig b) k i j p wr) :
    (procWord i x.cpu.external 14).toNat < 2 := by
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.entry.facts.covered
  have number := issue.number
  unfold nr at number
  rw [sim.state (cov.mono (Nat.le_of_lt pending.before))] at number
  have ax : procWord i x.cpu.external 14 = (traceWith e sig b j).cpu.GPR[0] :=
    pending.saved.words.result.read
  rw [ax,number]
  cases wr <;> decide

theorem retryWords (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y)
    (kept : Frames (roundSlot first n) y z)
    (own : stateWord z.cpu.external (roundSlot first n) = 2 →
      Frame (HeldBytes (roundSlot first n)) y.cpu.external z.cpu.external)
    (blocked : BlockedIO z i) : Frame (IssueBytes i) x.cpu.external z.cpu.external := by
  have last : Frame (HeldBytes i) y.cpu.external z.cpu.external := by
    by_cases eq : i = roundSlot first n
    · subst i
      exact own blocked.1
    exact kept.peer i eq
  have mid : stateWord y.cpu.external i = 2 :=
    (last.load (n := 32) ((ParkedBytes.state i).mono fun _ hp =>
      HeldBytes.ofParked hp)).symm.trans blocked.1
  have state := originBefore h out mid
  exact ((retryPeerFrame h out (.inr state)).held.trans last).mono
    fun _ hp => hp.held

private theorem afterBody (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (old : Sleepers w e sig b d x)
    (cut : ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) d x t a)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y)
    (body : BodyHistory e sig b (roundSlot first n) (procWord (roundSlot first n) x.cpu.external 14)
      t a r y)
    (path : Span e sig (ParkAdvanceTick (roundSlot first n) w e sig) r y l z)
    (kept : Frames (roundSlot first n) y z)
    (own : stateWord z.cpu.external (roundSlot first n) = 2 →
      y.cpu.GPR[0] = kBlock ∧ Frame (HeldBytes (roundSlot first n)) y.cpu.external z.cpu.external) :
    Sleepers w e sig b l z := by
  obtain ⟨_,_,_,_,before,_,after,_⟩ := cut
  have dispatch := (before.trans after).map (Q := ParkScanTick w e sig none)
    fun _ _ _ _ _ step => parkDispatchScan step
  have pre := (dispatch.traced h.entry.facts.actual h.entry.facts.covered).2.2
  have callback := (out.history.traced h.facts.actual h.facts.covered).2.2
  obtain ⟨cov,_,tail⟩ := path.traced out.facts.actual out.facts.covered
  have dt := h.elapsed
  have tr := out.elapsed
  have rl : r ≤ l := path.fold (fun v _ => r ≤ v) (Nat.le_refl r)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  have front : RowSpan (traceWith e sig b) d t :=
    fun v lo hi => scanRows h.facts.boot.1 (pre v lo hi)
  have back : RowSpan (traceWith e sig b) r l :=
    fun v lo hi => advanceRows h.facts.boot.1 (tail v lo hi)
  apply old.carry
  intro i blocked
  have words := retryWords h out kept (fun b => (own b).2) blocked
  have prior := blocked.prior words
  refine ⟨prior,by omega,?_,words,?_,?_⟩
  · intro v lo hi hit
    rcases Nat.lt_or_ge v t with lt | ge
    · exact absurd ((pre v lo lt).root.1.1.1.priv.1.symm.trans hit.1) (by decide)
    rcases Nat.lt_or_ge v r with lt | later
    · exact absurd ((callback v ge lt).1.1.kernel.symm.trans hit.1) (by decide)
    exact absurd (((tail v later hi).checks (b := b) h.facts.boot.1).2.priv.symm.trans hit.1)
      (by decide)
  · intro ne
    apply (retryDispatchReads h i).trans
    refine Frame.trans ?_ (kept.reads i)
    by_cases eq : i = roundSlot first n
    · subst i
      exact body.blocked prior.2 ne (own blocked.1).1
    exact body.peer i eq
  intro j ip pending k p wr firstUser issue v lo hi xs event
  rcases Nat.lt_or_ge v t with lt | ge
  · exact front.noCommit h.facts.boot h.facts.covered lo lt event
  rcases Nat.lt_or_ge v r with lt | later
  · obtain ⟨owner,answer⟩ := body.commits firstUser ge lt event
    have eq := issue.role.trans owner
    subst i
    exact answer (scalarNumber h pending issue) (own blocked.1).1
  exact back.noCommit h.facts.boot cov later hi event

theorem advanceWith {P : Resume.Post}
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y)
    (next : ∀ {l z}, Span e sig (ParkAdvanceTick (roundSlot first n) w e sig) r y l z →
      Frames (roundSlot first n) y z →
      (stateWord z.cpu.external (roundSlot first n) = 2 →
        y.cpu.GPR[0] = kBlock ∧ Frame (HeldBytes (roundSlot first n)) y.cpu.external z.cpu.external) →
      P l z) :
    ParkTraceCosted (roundSlot first n) w e sig (fun l z =>
      ParkFacts w e sig b u ret false l z ∧ ScanPlan w e sig b u ret l z ∧ P l z) r y := by
  have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro q c ⟨path,_,restore,facts,_,_,two⟩
  have outside : Frame ParkOutside y.cpu.external c.cpu.external :=
    restore.frame.mono fun _ hp => ParkOutside.retry idle hp
  have kept := Frames.scan h.facts.boot.1 path outside (roundSlot first n)
  refine ⟨_,(facts.checkWakeTrace restore.cursor restore.pc restore.sp).history.weaken ?_⟩
  rintro l z ⟨tail,_,after,fr,hit⟩
  have write : Frame (WakeOutside (roundSlot first n)) c.cpu.external z.cpu.external := by
    split at fr
    · exact wake_outside fr
    exact fr.mono fun _ hp => hp.1
  have moved : Frames (roundSlot first n) c z :=
    ⟨fun _ ne => (ParkWake.other write ne).held,advanceReads facts.boot.1 tail write⟩
  have all := kept.trans moved
  refine ⟨after,scanAgain after h.entry.lt (beforeRescan h prev out all) hit,?_⟩
  have restoredPath := path.map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine next (restoredPath.trans tail) all ?_
  intro blocked
  by_cases yes : retryWrite c.cpu.external (roundSlot first n) c.cpu.GPR[0]
  · rw [ite_eq_left yes] at fr
    exact absurd ((ParkWake.run fr).symm.trans blocked) (by decide)
  rw [ite_eq_right yes] at fr
  refine ⟨?_,(ParkOutside.peer outside (roundSlot first n)).held.trans
    (fr.mono fun _ hp => hp.input)⟩
  exact Classical.byContradiction fun ne => yes ⟨two,fun eq => ne (restore.result.symm.trans eq)⟩

theorem advanceCarries : AdvanceCarries := by
  intro w e sig b u ret idle first n flag d x t a m r y h
  dsimp only
  intro old prev cut out body
  exact advanceWith (P := Sleepers w e sig b) h prev out fun path kept own =>
    afterBody h old cut out body path kept own

end Kernel.Proofs.Direct.PipeRetry
