import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchNextChoice
import Kernel.Proofs.FamilyExecCommitPending

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Harness.Spec.Runtime
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution (SignalSchedule)
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Checked.Execution (traceWith)

theorem execAtNext {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j m l : Nat}
    (cuts : ImageCuts) (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (jm : j < m) (ml : m ≤ l)
    (ready : Assembly.Slice.ExecFreshReady w e sig b i m (traceWith e sig b m)) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Unchanged i (s m) (s l) ∧
      ∃ ip sp, RoleLoader.Context (s m).cpu.external i ip sp ∧
        ProcessView.Fresh (s l) ip sp := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have checked := sim.covered.mp cov
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  have away : ProcessView.Away (traceWith e sig b) i m l := by
    intro t mt tl
    have missed := next.away t (Nat.lt_trans jm mt) tl
    unfold ProcessView.User at missed
    rw [sim.state (cov.mono (Nat.le_of_lt tl))] at missed
    exact missed
  have alive : ∀ t, m ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i :=
    fun t mt tl => nextLive boot cov next t (Nat.le_trans (Nat.le_of_lt jm) mt) tl
  obtain ⟨u,ret,t,a,mt,tl,facts,pick,fr,mem⟩ :=
    ImageCuts.choice cuts boot checked (approachFresh ready) ready.runnable ml stop away alive
  obtain ⟨ip,sp,ctx,low,high⟩ := ready.fresh
  have waiting : WaitingFresh i ip sp (traceWith e sig b m) (traceWith e sig b m) :=
    ⟨ctx,ready.runnable,.refl _⟩
  have live := alive t mt tl
  rw [facts.actual] at live
  have saved := waiting.issueFrame fr (facts.peers i live).2 mem
  obtain ⟨fresh,flags,unchanged,_⟩ := saved.chosen facts pick low high mt tl checked away stop
  dsimp only
  rw [sim.state (cov.mono ml),sim.state cov]
  exact ⟨unchanged,ip,sp,ctx,ProcessLaunch.freshOf fresh flags⟩

theorem execReturns (cuts : ImageCuts) :
    AfterStart fun r k n =>
      ∀ i j l m, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
        ProcessView.Call large r.state i j → ProcessView.nr r.state j = 23 → j < m → m ≤ l →
        SlotModel.ProcessRun.Family.ExecFreshVisit r.world r.env r.signals r.initial j i m
          (traceWith r.env r.signals r.initial m) →
        ProcessView.Fresh (r.state l) (r.state l).cpu.RIP (r.state l).cpu.GPR[4] := by
  intro r _ _ k n _ cov i j l m _ hi next _ _ jm ml visit
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  obtain ⟨_,ip,sp,_,fresh⟩ := execAtNext cuts boot (cov.mono hi) next jm ml visit.toExecFreshReady
  have rip : (r.state l).cpu.RIP = ip := fresh.rip
  have rsp : (r.state l).cpu.GPR[4] = sp := fresh.gpr 4 (by decide)
  rw [rip,rsp]
  exact fresh

end Harness.Proofs.ProcessWorkspace.StartView
