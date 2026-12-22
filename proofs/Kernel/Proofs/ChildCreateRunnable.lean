import Kernel.Proofs.ChildCreateApproach
import Kernel.Proofs.ChildCreateWorker
import Kernel.Proofs.ProcessSwitchPeer

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkFacts ParkChoice)
open SlotModel.Schedule (stateWord ChangeBytes ParkedBytes HeldBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
open ProcessSwitch (Approach PeerArrival installByUser peerLanding trapInstallByUser peerTrapLanding
  readyPick)
open ProcessView (link User)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l : Nat} {p v : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
private theorem arrivalReady (arrived : PeerArrival w e sig b v k x l)
    (run : stateWord x.cpu.external p = 1)
    (silent : ∀ t, k ≤ t → t < l → (traceWith e sig b t).cpu.CPL ≠ 3)
    (other : ¬ User (traceWith e sig b) l p) :
    stateWord (traceWith e sig b l).cpu.external p = 1 := by
  obtain ⟨d,y,lo,hi,act,cpu,peers,_⟩ := arrived
  have eq : d = l := (Nat.eq_or_lt_of_le hi).resolve_right fun lt =>
    silent d (Nat.le_of_lt lo) lt (by rw [act]; exact cpu.ready.slot.user.cpl)
  subst d
  have ne : p ≠ v := by
    intro h
    subst v
    apply other
    unfold User
    rw [act]
    exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
  rw [act]
  exact (peers p ne).state.trans run

private theorem pickReady {u : Option (Fin 16)} {ret : Addr}
    (facts : ParkFacts w e sig b u ret false k x)
    (active : stateWord x.cpu.external v = 1) (pick : ParkChoice v ret (view x))
    (run : stateWord x.cpu.external p = 1) (le : k ≤ l)
    (user : (traceWith e sig b l).cpu.CPL = 3)
    (silent : ∀ t, k ≤ t → t < l → (traceWith e sig b t).cpu.CPL ≠ 3)
    (other : ¬ User (traceWith e sig b) l p)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live link (traceWith e sig b t) p) :
    stateWord (traceWith e sig b l).cpu.external p = 1 ∨
      Again w e sig b p (fun _ => True) k l := by
  have guard : RejectKeeps p (fun _ => True) :=
    ⟨fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩
  rcases facts.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,d,c,lo,hi,_,inst⟩ :=
      installByUser facts kernel (allowed.imp_right And.right) pick active le user
    have still : stateWord c.cpu.external p = 1 :=
      (inst.frame.load (n := 32) ((ParkedBytes.state p).mono
        fun _ hp => ChangeBytes.held o (HeldBytes.ofParked hp))).trans run
    rcases peerLanding inst.landing (Nat.le_of_lt hi) user with arrived | bad
    · exact .inl (arrivalReady arrived still (fun t h => silent t (by omega)) other)
    obtain ⟨r,z,dr,rest⟩ := guard.restart inst.landing bad still trivial
      (fun t h => live t (by omega)) (Nat.le_of_lt hi) user
    exact .inr ⟨r,z,by omega,rest⟩
  obtain ⟨q,z,d,c,lo,bound,hi,scan,word,point,fr⟩ :=
    trapInstallByUser facts allowed ctx pick active le user
  have was := (frame_live (c := x) (.refl _) v).mpr (.inl active)
  have status := (facts.peers v was).2.frame (fr.peer v)
  have current := (fr.peer v).state.trans active
  have still := (fr.peer p).state.trans run
  rcases peerTrapLanding point scan allowed current status (Nat.le_of_lt hi) user with arrived | bad
  · exact .inl (arrivalReady arrived still (fun t h => silent t (by omega)) other)
  obtain ⟨r,y,dr,rest⟩ := guard.trapRestart point scan allowed word bad still trivial
    (fun t h => live t (by omega)) (Nat.le_of_lt hi) user
  exact .inr ⟨r,y,by omega,rest⟩

private theorem otherReady (approach : Approach w e sig b k x)
    (run : stateWord x.cpu.external p = 1) (le : k ≤ l)
    (user : (traceWith e sig b l).cpu.CPL = 3)
    (silent : ∀ t, k ≤ t → t < l → (traceWith e sig b t).cpu.CPL ≠ 3)
    (other : ¬ User (traceWith e sig b) l p)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live link (traceWith e sig b t) p) :
    stateWord (traceWith e sig b l).cpu.external p = 1 := by
  suffices ∀ fuel : Nat, l < k + fuel → stateWord (traceWith e sig b l).cpu.external p = 1 from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨u,ret,facts,next⟩ := approach
    obtain ⟨t,y,v,kt,tl,atPick,active,pick,still⟩ :
        ∃ t y v, k ≤ t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t y ∧
          stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y) ∧
          stateWord y.cpu.external p = 1 := by
      rcases next with scan | ⟨v,active,pick⟩
      · obtain ⟨t,y,v,kt,tl,now,active,pick,_,peers⟩ :=
          readyPick facts.boot.1 user scan facts.actual facts.covered run le
        exact ⟨t,y,v,Nat.le_of_lt kt,tl,now,active,pick,(peers p run).state.trans run⟩
      exact ⟨k,x,v,Nat.le_refl _,le,facts,active,pick,run⟩
    rcases pickReady atPick active pick still tl user
      (fun i lo => silent i (Nat.le_trans kt lo)) other (fun i lo => live i (Nat.le_trans kt lo))
      with done | ⟨r,z,tr,rl,again,ready,_⟩
    · exact done
    exact ih again ready rl (fun i lo => silent i (by omega)) (fun i lo => live i (by omega))
      (by omega)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.Schedule (stateWord)
open ProcessView (link User)

theorem approachReady {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k l : Nat} {p : Fin 16}
    (approach : ProcessSwitch.Approach w e sig b k x)
    (run : stateWord x.cpu.external p = 1) (le : k ≤ l) (cov : CoveredPrefix e sig b l)
    (user : (traceWith e sig b l).cpu.CPL = 3)
    (silent : ∀ t, k ≤ t → t < l → (traceWith e sig b t).cpu.CPL ≠ 3)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live link (traceWith e sig b t) p) :
    stateWord (traceWith e sig b l).cpu.external p = 1 := by
  have boot : Booted pin w e b := by
    obtain ⟨_,_,facts,_⟩ := approach
    exact facts.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  by_cases here : User (traceWith e sig b) l p
  · rw [sim.state cov]
    exact (ProcessRun.field_load (Checked.Execution.traceWith e sig b l) p (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (ProcessBoundary.visit boot cov here).2.user.runnable)
  rw [sim.state cov] at user ⊢
  apply otherReady approach run le user
  · intro t lo hi
    rw [← sim.state (cov.mono (Nat.le_of_lt hi))]
    exact silent t lo hi
  · intro stop
    apply here
    unfold User at stop ⊢
    rw [sim.state cov]
    exact stop
  intro t lo hi
  rw [← sim.state (cov.mono hi)]
  exact live t lo hi

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.Schedule (stateWord)
open ProcessView (link User)

theorem peerTablesFromVisits (slots : ApproachFrame) (exclusive : ApproachExclusive)
    (frame : WorkerHistory)
    (step : ∀ {w e sig b d j}, Booted pin w e b → CoveredPrefix e sig b j →
      let s := traceWith e sig b
      d < j → (s d).cpu.CPL = 3 → (s j).cpu.CPL = 3 →
      (∀ t, d < t → t < j → (s t).cpu.CPL ≠ 3) → ¬ User s d 1 →
      (∀ t, d ≤ t → t ≤ j → Transport.live link (s t) 1) →
      stateWord (s d).cpu.external 1 = 1 → ∀ q, Exclusive (s d) q →
      stateWord (s j).cpu.external 1 = 1 ∧ Exclusive (s j) q) : PeerTables := by
  intro w e sig b j ip result t x m l _wait ready early le cov next
  have sim := ProcessBoundary.replay (sig := sig) ready.boot
  have away : ∀ h, m ≤ h → h < l → ¬ User (traceWith e sig b) h 1 :=
    fun h lower => next.away h (Nat.lt_of_lt_of_le early lower)
  rw [← sim.state cov]
  refine ⟨(savedWorker (firstWorker slots exclusive) frame ready le cov next.stop away).available,?_⟩
  intro q initial
  let s := traceWith e sig b
  have live : ∀ t, m ≤ t → t ≤ l → Transport.live link (s t) 1 :=
    fun t lo => workerLive ready.boot cov next.stop (Nat.le_trans (Nat.le_of_lt early) le)
      next.start.1 t (Nat.le_trans (Nat.le_of_lt early) lo)
  obtain ⟨u,lo,hi,user,silent⟩ := firstAfter (s := s) le next.stop.1
  have alive := fun t (a : m ≤ t) (b : t ≤ u) => live t a (Nat.le_trans b hi)
  have approach := ProcessSwitch.approachAnswer ready
  have held : Exclusive (s u) q :=
    exclusive approach ready.runnable lo (cov.mono hi) user silent alive q initial
  have run : stateWord (s u).cpu.external 1 = 1 :=
    approachReady approach ready.runnable lo (cov.mono hi) user silent alive
  suffices ∀ fuel : Nat, l < u + fuel → Exclusive (s l) q from this (l+1) (by omega)
  intro fuel
  clear alive silent
  induction fuel generalizing u with
  | zero => omega
  | succ fuel ih =>
    intro bound
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact held
    obtain ⟨v,after,before,mode,gap⟩ := firstAfter (s := s) (m := u+1) lt next.stop.1
    obtain ⟨active,kept⟩ := step ready.boot (cov.mono before) after user mode gap
      (away u lo lt) (fun t a b => live t (Nat.le_trans lo a) (Nat.le_trans b before)) run q held
    exact ih v (Nat.le_trans lo (Nat.le_of_lt after)) before mode kept active (by omega)

end Kernel.Proofs.Direct.ChildCreate
