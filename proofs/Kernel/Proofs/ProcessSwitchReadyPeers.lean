import Kernel.Proofs.ProcessSwitchReadyVisit
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (UserResources PeerFrame)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l j : Nat} {i : Fin 16}
  {ip result : Addr} {P : PlatformState → Prop}

def CallsKeep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (P : PlatformState → Prop) (j l : Nat) : Prop :=
  ∀ {t v n addr}, j < t → t < l → i ≠ v → PhysicalEntry LiveQueueVisits w e sig b t v →
    IssuedCall w e sig b t v n addr → P (traceWith e sig b (t+1)) →
    PeerCut w e sig b P t l

theorem cutVisit {R : Prop} (keep : Retained w e sig b i P)
    (ready : ∀ {a : PlatformState}, P a → stateWord a.cpu.external i = 1)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (finish : ∀ {u ret t a}, j ≤ t → t ≤ l → P a →
      ParkFacts w e sig b u ret false t a → ParkChoice i ret (view a) → R)
    (lo : j ≤ k) (cut : PeerCut w e sig b P k l) :
    R ∨ PeerVisit e sig b P k l := by
  obtain ⟨t,y,kt,tl,held,u,ret,facts,next⟩ := cut
  have follow {q a u ret} (kq : k < q) (ql : q ≤ l) (old : P a)
      (p : ParkFacts w e sig b u ret false q a) (scan : ScanPlan w e sig b u ret q a) :
      R ∨ PeerVisit e sig b P k l := by
    have pick := readyPick p.boot.1 stop.1 scan p.actual p.covered (ready old) ql
    rcases readyVisit keep ready stop finish (by omega) ql old pick with
      done | ⟨d,qd,dl,user,state⟩
    · exact .inl done
    exact .inr ⟨d,by omega,dl,user,state⟩
  rcases next with scan | ⟨v,run,pick⟩
  · exact follow kt tl held facts scan
  by_cases same : i = v
  · subst v
    exact .inl (finish (by omega) tl held facts pick)
  rcases peerStep keep held stop tl same facts pick run with
    ⟨d,td,dl,user,state⟩ | ⟨q,a,tq,ql,still,wait,round⟩
  · exact .inr ⟨d,by omega,dl,user,state⟩
  have after := wait.parkFacts (fun _ no => nomatch no)
  exact follow (by omega) (Nat.le_of_lt ql) still after (scanRound after round)

theorem afterPeers {R : Prop} (keep : Retained w e sig b i P)
    (ready : ∀ {a : PlatformState}, P a → stateWord a.cpu.external i = 1)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (finish : ∀ {u ret t a}, j ≤ t → t ≤ l → P a →
      ParkFacts w e sig b u ret false t a → ParkChoice i ret (view a) → R)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (away : ProcessView.Away (traceWith e sig b) i j l)
    (calls : CallsKeep w e sig b i P j l) (lo : j ≤ k) (visit : PeerVisit e sig b P k l) : R := by
  obtain ⟨d,kd,dl,user,old⟩ := visit
  refine peerVisits boot cov dl user stop (fun t dt tl => away t (by omega) tl) old
    (fun h src path ne => keep.peer h (PeerFrame.user src path ne)) ?_
  rintro t v dt tl ne ⟨entry,route⟩ pending
  apply cutVisit keep ready stop finish (by omega)
  rcases route with ⟨n,addr,call⟩ | trap
  · exact calls (by omega) tl ne entry call pending
  exact faultCut keep entry trap ne pending tl stop.1

theorem SavedIssue.answerComplete (s : SavedIssue w e sig b j i ip result 1 x)
    (p : AnswerReady w e sig b (UserResources w) i result k x)
    (lo : j ≤ k) (le : k ≤ l) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : CallsKeep w e sig b i (SavedIssue w e sig b j i ip result 1) j l) :
    Completed w e sig b j i ip result l := by
  rcases s.answerVisit p lo le cov next with done | visit
  · exact done
  have sim := ProcessBoundary.replay (sig := sig) p.boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  have away : ProcessView.Away (traceWith e sig b) i j l := by
    intro t lower upper
    have missed := next.away t lower upper
    unfold ProcessView.User at missed
    rw [sim.state (cov.mono (Nat.le_of_lt upper))] at missed
    exact missed
  refine afterPeers (retainedIssue (.inl rfl)) (fun h => h.state) stop ?_ p.boot
    (sim.covered.mp cov) away calls lo visit
  intro u ret t a jt tl held facts pick
  obtain ⟨c,returned,_,clear⟩ := held.chosen facts pick jt tl cov next
  exact ⟨c,returned,clear⟩

end Kernel.Proofs.Direct.ProcessSwitch
