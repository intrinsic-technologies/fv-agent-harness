import Kernel.Proofs.ProcessSwitchReadyPeers
import Kernel.Proofs.ProcessSwitchPeerReads
import Kernel.Proofs.ProcessSwitchPickReads
import Kernel.Proofs.ProcessSwitchTrapFresh
import Kernel.Proofs.ProcessLaunchVisit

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

theorem readyReadsVisit {R : Prop} (keep : RetainsReads w e sig b i P)
    (ready : ∀ {a : PlatformState}, P a → stateWord a.cpu.external i = 1)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (finish : ∀ {u ret t a}, j ≤ t → t ≤ l → P a →
      ParkFacts w e sig b u ret false t a → ParkChoice i ret (view a) → R)
    (lo : j ≤ k) (le : k ≤ l) (initial : P x) (choice : PickedReads w e sig b u ret k x l) :
    R ∨ PeerVisit e sig b P k l := by
  suffices ∀ fuel : Nat, l < k + fuel → R ∨ PeerVisit e sig b P k l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨t,y,v,kt,tl,facts,run,pick,_,fr⟩ := choice
    obtain ⟨ctx,reads⟩ := fr i (ready initial)
    have pending : P y := keep.peer initial ctx reads
    by_cases same : i = v
    · subst v
      exact .inl (finish (by omega) tl pending facts pick)
    rcases peerReadsStep keep pending stop tl same facts pick run with
      ⟨d,td,dl,user,old⟩ | ⟨q,c,tq,ql,still,scan,round⟩
    · exact .inr ⟨d,by omega,dl,user,old⟩
    have restart := scan.parkFacts (fun _ no => nomatch no)
    have upper := Nat.le_of_lt ql
    have again := readyPickReads scan.boot.1 stop.1 (scanRound restart round) scan.actual
      scan.covered (ready still) upper
    rcases ih (by omega) upper still again (by omega) with done | ⟨d,qd,dl,user,old⟩
    · exact .inl done
    exact .inr ⟨d,by omega,dl,user,old⟩

theorem cutReadsVisit {R : Prop} (keep : RetainsReads w e sig b i P)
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
    have pick := readyPickReads p.boot.1 stop.1 scan p.actual p.covered (ready old) ql
    rcases readyReadsVisit keep ready stop finish (by omega) ql old pick with
      done | ⟨d,qd,dl,user,state⟩
    · exact .inl done
    exact .inr ⟨d,by omega,dl,user,state⟩
  rcases next with scan | ⟨v,run,pick⟩
  · exact follow kt tl held facts scan
  by_cases same : i = v
  · subst v
    exact .inl (finish (by omega) tl held facts pick)
  rcases peerReadsStep keep held stop tl same facts pick run with
    ⟨d,td,dl,user,state⟩ | ⟨q,a,tq,ql,still,wait,round⟩
  · exact .inr ⟨d,by omega,dl,user,state⟩
  have after := wait.parkFacts (fun _ no => nomatch no)
  exact follow (by omega) (Nat.le_of_lt ql) still after (scanRound after round)

def FreshCuts : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {k l j : Nat} {i v : Fin 16} {ip sp : Addr},
    Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k →
    CoveredPrefix e sig b l → ProcessView.FirstVisit (traceWith e sig b) i l →
    i.val < 3 → i.val ≠ 0 → k ≤ j → j < l → i ≠ v →
    KernelVisit w e sig b j v →
    WaitingFresh i ip sp (traceWith e sig b k) (traceWith e sig b (j+1)) →
    PeerCut w e sig b (WaitingFresh i ip sp (traceWith e sig b k)) j l

theorem freshVisitsOfCuts (cuts : FreshCuts) : ProcessLaunch.FreshVisits := by
  intro w e sig b k l i ip sp boot first cov vis small nz wait lo hi
  refine freshVisitOfKernel boot first cov vis wait ?_
  intro j v kj jl ne site held
  have stop := cuts boot first cov vis small nz kj jl ne site held
  refine cutReadsVisit retainedFresh (fun h => h.ready) vis.1 ?_ kj stop
  intro u ret t a kt tl pending facts pick
  exact pending.chosen facts pick lo hi kt tl cov (fun j _ jl => vis.2 j jl) vis.1

end Kernel.Proofs.Direct.ProcessSwitch
