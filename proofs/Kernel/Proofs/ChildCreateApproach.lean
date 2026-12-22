import Kernel.Proofs.ChildCreateApproachSpec
import Kernel.Proofs.ChildCreateRejected

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView (User link)

omit [Kernel.Proofs.NetworkConfig] in
theorem firstAfter {s : TraceStates} {m l : Nat} (le : m ≤ l) (stop : (s l).cpu.CPL = 3) :
    ∃ u, m ≤ u ∧ u ≤ l ∧ (s u).cpu.CPL = 3 ∧
      ∀ t, m ≤ t → t < u → (s t).cpu.CPL ≠ 3 := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases earlier : ∃ q, m ≤ q ∧ q < l ∧ (s q).cpu.CPL = 3
    · obtain ⟨q,lo,hi,atQ⟩ := earlier
      obtain ⟨u,h,up,atU,silent⟩ := ih q hi lo atQ
      exact ⟨u,h,Nat.le_trans up (Nat.le_of_lt hi),atU,silent⟩
    exact ⟨l,le,Nat.le_refl _,stop,fun t lo hi h => earlier ⟨t,lo,hi,h⟩⟩

theorem workerLive {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {u l : Nat} (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (stop : User (traceWith e sig b) l 1) (le : u ≤ l)
    (start : (traceWith e sig b u).cpu.CPL = 3) :
    ∀ t, u ≤ t → t ≤ l → Transport.live link (traceWith e sig b t) 1 := by
  have src := (ProcessBoundary.visit hb cov stop).2.user
  have sim := ProcessBoundary.replay (sig := sig) hb
  obtain ⟨_,k,_,first,hist⟩ := (src.system.roles.boot 1 (.inl src.runnable) (by decide)).1
  have lo : k ≤ u := Nat.le_of_not_lt fun lt => first.2 u lt (by
    rw [← sim.state (cov.mono le)]
    exact start)
  intro t low high
  rw [sim.state (cov.mono high)]
  exact (hist t (Nat.le_trans lo low) high).1

theorem firstWorker (slots : ApproachFrame) (exclusive : ApproachExclusive) : FirstWorker := by
  intro w e sig b result m x l ready le cov stop
  obtain ⟨u,lo,hi,user,silent⟩ := firstAfter (s := traceWith e sig b) le stop.1
  have sim := ProcessBoundary.replay (sig := sig) ready.boot
  obtain ⟨j,early,seen⟩ := ready.seen
  rw [← sim.state (cov.mono (Nat.le_trans early le))] at seen
  have history := workerLive ready.boot cov stop (Nat.le_trans early le) seen
  have live : ∀ t, m ≤ t → t ≤ u → Transport.live link (traceWith e sig b t) 1 :=
    fun t a b => history t (Nat.le_trans early a) (Nat.le_trans b hi)
  have approach := ProcessSwitch.approachAnswer ready
  have keep := slots approach 1 ready.runnable lo (cov.mono hi) user silent live
  exact ⟨u,lo,hi,user,⟨keep.index,keep.fields⟩,
    exclusive approach ready.runnable lo (cov.mono hi) user silent live⟩

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (ChangeBytes stateWord HeldBytes ParkedBytes)
open SlotModel.FsRecovery.Slice (switch_fields)
open SlotModel.ProcessRun.Orphan (frame_live)
open ProcessSwitch (installByUser trapInstall trapPreserved byUser)
open FsRun (TableBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {p : Fin 16} {k j l : Nat} {P : PlatformState → Prop}

private theorem Again.earlier (h : Again w e sig b p P j l) (le : k ≤ j) :
    Again w e sig b p P k l := by
  obtain ⟨d,c,lt,rest⟩ := h
  exact ⟨d,c,Nat.lt_of_le_of_lt le lt,rest⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem runChange {o : Fin 16} (h : Frame (ChangeBytes o) x.cpu.external y.cpu.external)
    (run : stateWord x.cpu.external p = 1) : stateWord y.cpu.external p = 1 := by
  exact (h.load (n := 32) ((ParkedBytes.state p).mono
    fun _ hp => ChangeBytes.held o (HeldBytes.ofParked hp))).trans run

theorem restoreKeeps (keep : ScanInvariant p P) (reject : RejectKeeps p P) :
    RestoreKeeps p P := by
  dsimp only [RestoreKeeps]
  intro w e sig b u ret k x l v facts active pick run old le user silent live
  rcases facts.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,d,c,lo,hi,_,inst⟩ :=
      installByUser facts kernel (allowed.imp_right And.right) pick active le user
    have frame := switch_fields (i := o) inst.frame
    have mid : P c := keep.tables frame old
    have ready := runChange (x := x) (y := c) inst.frame run
    have bound := Nat.le_of_lt hi
    rcases landTables inst.landing bound user (fun t a => silent t (by omega)) with done | bad
    · exact .inl (keep.tables done mid)
    exact .inr (Again.earlier (reject.restart inst.landing bad ready mid
      (fun t a => live t (by omega)) bound user) (Nat.le_of_lt lo))
  obtain ⟨n,cost,plan⟩ := (facts.scan facts.clearOwner).loadTrace allowed ctx pick active
  have log := plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ s => .inl s
  obtain ⟨q,z,lo,hi,_,_,pre,ctx',loc,word,atZ,_⟩ :=
    byUser log (fun tick => tick.root.1.1.1.priv.1) facts.actual facts.covered le user
  obtain ⟨d,c,bound,lt,point⟩ := trapInstall pre.state ctx' loc word atZ hi user
  have start : Frame ParkOutside x.cpu.external z.cpu.external :=
    pre.frame.mono fun _ hp => ParkOutside.idle hp
  have endAt : Frame TableBytes z.cpu.external c.cpu.external :=
    switch_fields (i := 0) (point.reached.loaded.frame.mono fun _ hp =>
      ChangeBytes.install (i := 0) hp)
  have mid : P c := keep.tables ((parkTables start).trans endAt) old
  have peer (r : Fin 16) := (ParkOutside.peer start r).trans
    ((trapPreserved facts.boot.1 point).peer r)
  have was := (frame_live (c := x) (.refl _) v).mpr (.inl active)
  have status := (facts.peers v was).2.frame (peer v)
  have current := (peer v).state.trans active
  have ready := (peer p).state.trans run
  have upper := Nat.le_of_lt lt
  rcases trapLandTables point pre.state allowed current status upper user
      (fun t a => silent t (by omega)) with done | bad
  · exact .inl (keep.tables done mid)
  exact .inr (Again.earlier (reject.trapRestart point pre.state allowed atZ bad ready mid
    (fun t a => live t (by omega)) upper user) (by omega))

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.Schedule (stateWord)
open ProcessSwitch (Approach)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {p : Fin 16} {m l : Nat} {P : PlatformState → Prop}

theorem approachKeep (keep : ScanInvariant p P) (reject : RejectKeeps p P)
    (approach : Approach w e sig b m x) (run : stateWord x.cpu.external p = 1)
    (old : P x) (le : m ≤ l) (cov : CoveredPrefix e sig b l)
    (user : (traceWith e sig b l).cpu.CPL = 3)
    (silent : ∀ t, m ≤ t → t < l → (traceWith e sig b t).cpu.CPL ≠ 3)
    (live : ∀ t, m ≤ t → t ≤ l → Transport.live ProcessView.link (traceWith e sig b t) p) :
    P (traceWith e sig b l) := by
  have boot : Booted pin w e b := by
    obtain ⟨_,_,facts,_⟩ := approach
    exact facts.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  rw [sim.state cov] at user ⊢
  refine keep.through (restoreKeeps keep reject) approach run old le user ?_ ?_
  · intro t lo hi
    rw [← sim.state (cov.mono (Nat.le_of_lt hi))]
    exact silent t lo hi
  intro t lo hi
  rw [← sim.state (cov.mono hi)]
  exact live t lo hi

theorem approachFrame (channels : ParkChannels) (cells : RejectionCells) : ApproachFrame := by
  dsimp only [ApproachFrame]
  intro w e sig b m x l approach p run le cov user silent live
  exact approachKeep (.slot channels x p) (.slot cells x p) approach run (.refl x p)
    le cov user silent live

theorem approachExclusive (retry : RetryExclusive)
    (reject : ∀ q, RejectKeeps 1 (fun x => Exclusive x q)) : ApproachExclusive := by
  dsimp only [ApproachExclusive]
  intro w e sig b m x l approach run le cov user silent live q old
  exact approachKeep (.privatePipe retry q) (reject q) approach run old le cov user silent live

end Kernel.Proofs.Direct.ChildCreate
