import Kernel.Proofs.ProcessSwitchPeer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l j : Nat} {i : Fin 16} {u : Option (Fin 16)}
  {ret ip result : Addr} {P : PlatformState → Prop}

theorem readyVisit {R : Prop} (keep : Retained w e sig b i P)
    (ready : ∀ {a : PlatformState}, P a → stateWord a.cpu.external i = 1)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (finish : ∀ {u ret t a}, j ≤ t → t ≤ l → P a →
      ParkFacts w e sig b u ret false t a → ParkChoice i ret (view a) → R)
    (lo : j ≤ k) (le : k ≤ l) (initial : P x) (choice : Picked w e sig b u ret k x l) :
    R ∨ PeerVisit e sig b P k l := by
  suffices ∀ fuel : Nat, l < k + fuel → R ∨ PeerVisit e sig b P k l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨t,y,v,kt,tl,facts,run,pick,_,fr⟩ := choice
    have pending : P y := keep.peer initial (fr i (ready initial))
    by_cases same : i = v
    · subst v
      exact .inl (finish (by omega) tl pending facts pick)
    rcases peerStep keep pending stop tl same facts pick run with
      ⟨d,td,dl,user,old⟩ | ⟨q,c,tq,ql,still,scan,round⟩
    · exact .inr ⟨d,by omega,dl,user,old⟩
    have restart := scan.parkFacts (fun _ no => nomatch no)
    have upper := Nat.le_of_lt ql
    have again := readyPick scan.boot.1 stop.1 (scanRound restart round) scan.actual
      scan.covered (ready still) upper
    rcases ih (by omega) upper still again (by omega) with done | ⟨d,qd,dl,user,old⟩
    · exact .inl done
    exact .inr ⟨d,by omega,dl,user,old⟩

def Completed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr) (l : Nat) : Prop :=
  ∃ c, Returned w e sig b j i ip result l c ∧ FetchClear c

theorem SavedIssue.answerVisit (s : SavedIssue w e sig b j i ip result 1 x)
    (p : AnswerReady w e sig b (UserResources w) i result k x)
    (lo : j ≤ k) (le : k ≤ l) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    Completed w e sig b j i ip result l ∨
      PeerVisit e sig b (SavedIssue w e sig b j i ip result 1) k l := by
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [(ProcessBoundary.replay (sig := sig) p.boot).state cov] at stop
  refine readyVisit (retainedIssue (.inl rfl)) (fun h => h.state) stop ?_ lo le s
    (answerPick p le stop.1)
  intro u ret t a jt tl held facts pick
  obtain ⟨c,returned,_,clear⟩ := held.chosen facts pick jt tl cov next
  exact ⟨c,returned,clear⟩

end Kernel.Proofs.Direct.ProcessSwitch
