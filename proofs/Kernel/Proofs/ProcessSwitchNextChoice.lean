import Kernel.Proofs.ProcessSwitchChoice
import Kernel.Proofs.ProcessSwitchExecReturns

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 630000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i : Fin 16} {m j l q : Nat} {ip result : Addr}

private theorem nextInterval (boot : Booted pin w e b) (lo : j < m)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    CoveredPrefix e sig b l ∧ ProcessView.User (traceWith e sig b) l i ∧
      ProcessView.Away (traceWith e sig b) i m l := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  refine ⟨sim.covered.mp cov,stop,?_⟩
  intro t mt tl
  have missed := next.away t (by omega) tl
  unfold ProcessView.User at missed
  rw [sim.state (cov.mono (Nat.le_of_lt tl))] at missed
  exact missed

theorem ChoiceVisits.execReturns (choice : ChoiceVisits) (boot : Booted pin w e b) :
    ExecReturns w e sig b := by
  intro i j t m l x ready jm ml _ reads cov next
  obtain ⟨checked,stop,away⟩ := nextInterval boot jm cov next
  have alive : ∀ r, m ≤ r → r ≤ l → Transport.live ProcessRun.lm (traceWith e sig b r) i :=
    fun r mr rl => nextLive boot cov next r (by omega) rl
  obtain ⟨u,ret,r,a,mr,rl,facts,pick,fr,mem⟩ :=
    choice boot checked (approachFresh ready) ready.runnable ml stop away alive
  obtain ⟨addr,sp,ctx,low,high⟩ := ready.fresh
  have waiting : WaitingFresh i addr sp (traceWith e sig b t) x := ⟨ctx,ready.runnable,reads⟩
  have live := alive r mr rl
  rw [facts.actual] at live
  have saved := waiting.issueFrame fr (facts.peers i live).2 mem
  obtain ⟨fresh,flags,unchanged,_⟩ := saved.chosen facts pick low high mr rl checked away stop
  exact ⟨unchanged,(ProcessLaunch.freshOf fresh flags).gpr 0 (by decide)⟩

theorem ChoiceVisits.reply (choice : ChoiceVisits)
    (wait : Waiting w e sig b j i ip result 1 q x)
    (ready : AnswerReady w e sig b (UserResources w) i result m x)
    (jm : j < m) (ml : m ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ∃ c, Returned w e sig b j i ip result l c ∧
      Frame (UserState.Reads i) (traceWith e sig b q).cpu.external c.cpu.external ∧
      FetchClear c := by
  obtain ⟨checked,stop,away⟩ := nextInterval ready.boot jm cov next
  obtain ⟨u,ret,r,a,mr,rl,facts,pick,fr,mem⟩ :=
    choice ready.boot checked (approachAnswer ready) ready.runnable ml stop away
      fun t mt tl => nextLive ready.boot cov next t (by omega) tl
  have saved : Waiting w e sig b j i ip result 1 q a :=
    ⟨wait.saved.frame fr,wait.reads.trans mem⟩
  obtain ⟨c,done,_,read,clear⟩ := saved.chosen facts pick (by omega) rl cov next
  exact ⟨c,done,read,clear⟩

end Kernel.Proofs.Direct.ProcessSwitch
