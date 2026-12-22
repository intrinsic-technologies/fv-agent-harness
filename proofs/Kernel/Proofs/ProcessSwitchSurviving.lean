import Kernel.Proofs.ProcessSwitchCallResult
import Kernel.Proofs.ProcessSwitchWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedAt AnswerWords)
open Assembly.Slice (UserResources)
open RunGuardCold (AnswerReady)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i v : Fin 16} {j l k : Nat}
    {ip addr result : Addr} {status : BitVec 32}

def SurvivingCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) : Prop :=
  let s := traceWith e sig b
  IssuedAt w e s j i ip ∧ ∃ m a r, j < m ∧ m ≤ l ∧
    AnswerReady w e sig b (UserResources w) i r m a ∧
    AnswerWords i (view (s (j+1))) r a.cpu.external ∧
    ∀ v, v ≠ i → Transport.live ProcessRun.lm (s j) v → Transport.live ProcessRun.lm a v →
      Frame (IssueBytes v) (s j).cpu.external a.cpu.external

theorem SurvivingCut.peer (out : SurvivingCut w e sig b k i addr l)
    (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (ne : v ≠ i) (kind : status = 1 ∨ status = 2)
    (old : SavedIssue w e sig b j v ip result status (traceWith e sig b (k+1)))
    (jk : j < k) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) v j l) :
    PeerCut w e sig b (SavedIssue w e sig b j v ip result status) k l := by
  obtain ⟨_,m,a,r,km,ml,ready,_,peer⟩ := out
  have live := nextLive ready.boot cov next m (by omega) ml
  rw [ready.actual] at live
  have before := beforePeer (retainedIssue kind) entry ne old
  exact ⟨m,a,km,ml,before.frame (peer v ne ((retainedIssue kind).live before) live),
    approachAnswer ready⟩

theorem SurvivingCut.registers (out : SurvivingCut w e sig b j i ip l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : PreservesIssues w e sig b i j l) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Registers s j l ∧ FetchClear (s l) := by
  obtain ⟨issued,m,a,r,jm,ml,ready,words,_⟩ := out
  have id := nextPid ready.boot cov next (Nat.le_of_lt jm) ml
  rw [ready.actual] at id
  have saved : SavedIssue w e sig b j i ip r 1 a :=
    ⟨issued,words,id,ready.runnable,ready.peers.mode⟩
  obtain ⟨_,land,clear⟩ := saved.answerComplete ready (Nat.le_of_lt jm) ml cov next
    (calls _ _ _ (.inl rfl))
  have sim := ProcessBoundary.replay (sig := sig) ready.boot
  refine ⟨(land.registers sim next.order).1,?_⟩
  rw [sim.state cov,land.actual]
  exact clear

end Kernel.Proofs.Direct.ProcessSwitch
