import Kernel.Proofs.ProcessSwitchChoiceVisit
import Kernel.Proofs.ProcessSwitchPeerCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord ChangeBytes ParkedBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
open Assembly.Slice (PeerFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {m l : Nat}

private structure RunnableImage (i : Fin 16) (x a : PlatformState) : Prop where
  issue : Frame (IssueBytes i) x.cpu.external a.cpu.external
  reads : Frame (UserState.Reads i) x.cpu.external a.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
private theorem RunnableImage.ready (h : RunnableImage i x a) (run : stateWord x.cpu.external i = 1) :
    stateWord a.cpu.external i = 1 := by
  have fr := h.issue.mono (Q := ParkedBytes i) fun _ hp => .inr hp
  exact (fr.load (n := 32) (ParkedBytes.state i)).trans run

private theorem keepRunnable (run : stateWord x.cpu.external i = 1) :
    RetainsReads w e sig b i (RunnableImage i x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a h
    exact (frame_live (c := a) (.refl _) i).mpr (.inl (h.ready run))
  · intro a c h fr mem
    exact ⟨h.issue.trans (fr.held.mono fun _ hp => hp.held),h.reads.trans mem⟩
  · intro a c h fr mem
    exact ⟨h.issue.trans (fr.mono fun _ hp => hp.survivor),h.reads.trans mem⟩
  intro a c k t v o ret h inst path
  exact ⟨h.issue.trans (inst.frame.mono fun _ hp => ChangeBytes.held o hp.held),
    h.reads.trans (inst.reads path i)⟩

private theorem beginChoice {R : Prop}
    (start : Approach w e sig b m x) (run : stateWord x.cpu.external i = 1) (le : m ≤ l)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (finish : ∀ {u ret t a}, m ≤ t → t ≤ l → RunnableImage i x a →
      ParkFacts w e sig b u ret false t a → ParkChoice i ret (view a) → R) :
    R ∨ PeerVisit e sig b (RunnableImage i x) m l := by
  have init : RunnableImage i x x := ⟨.refl _,.refl _⟩
  have keep : RetainsReads w e sig b i (RunnableImage i x) := keepRunnable run
  obtain ⟨u,ret,p,next⟩ := start
  rcases next with scan | ⟨v,live,pick⟩
  · have first := readyPickReads p.boot.1 stop.1 scan p.actual p.covered run le
    exact readyReadsVisit keep (fun h => h.ready run) stop finish (Nat.le_refl m) le init first
  by_cases eq : i = v
  · subst v
    exact .inl (finish (Nat.le_refl _) le init p pick)
  rcases peerReadsStep keep init stop le eq p pick live with visit | ⟨t,y,mt,tl,old,scan,round⟩
  · exact .inr visit
  have facts := scan.parkFacts (fun _ no => nomatch no)
  exact cutReadsVisit keep (fun h => h.ready run) stop finish (Nat.le_refl m)
    ⟨t,y,mt,Nat.le_of_lt tl,old,_,_,facts,.inl (scanRound facts round)⟩

theorem ImageCuts.choice (cuts : ImageCuts) : ChoiceVisits := by
  intro w e sig b m x i l boot cov start run le stop away alive
  let R := ∃ u ret t a, m ≤ t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t a ∧
    ParkChoice i ret (view a) ∧ Frame (IssueBytes i) x.cpu.external a.cpu.external ∧
    Frame (UserState.Reads i) x.cpu.external a.cpu.external
  have finish : ∀ {u ret t a}, m ≤ t → t ≤ l → RunnableImage i x a →
      ParkFacts w e sig b u ret false t a → ParkChoice i ret (view a) → R :=
    fun mt tl pending facts pick => ⟨_,_,_,_,mt,tl,facts,pick,pending.issue,pending.reads⟩
  rcases beginChoice start run le stop finish with done | ⟨d,md,dl,user,old⟩
  · exact done
  have keep : RetainsReads w e sig b i (RunnableImage i x) := keepRunnable run
  refine peerVisits (R := R) boot cov dl user stop (fun t dt tl => away t (by omega) tl) old ?_ ?_
  · intro a c j r v pending src path ne
    exact keep.peer pending (PeerFrame.user src path ne)
      (path.fold (fun _ z => Frame (UserState.Reads i) a.cpu.external z.cpu.external)
        (.refl _) fun _ _ _ _ prev _ tick => prev.trans (tick.peerReads ne))
  intro j v dj jl ne site held
  have before := beforeReads keep site.1 ne held
  obtain ⟨t,jt,tl,app,fr,mem,_,_⟩ := cuts site ne jl cov stop.1
    fun r jr rl => alive r (by omega) rl
  exact cutReadsVisit keep (fun h => h.ready run) stop finish (by omega : m ≤ j)
    ⟨t,_,jt,tl,⟨before.issue.trans fr,before.reads.trans mem⟩,app⟩

end Kernel.Proofs.Direct.ProcessSwitch
