import Kernel.Proofs.FileExecResult
import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l t : Nat}

def ImageReturns (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {i j t m l x}, Assembly.Slice.ExecFreshReady w e sig b i m x →
    j < m → m ≤ l → t ≤ m →
    Frame (UserState.Reads i) (Checked.Execution.traceWith e sig b t).cpu.external x.cpu.external →
    CoveredPrefix e sig b l → ProcessView.Next (traceWith e sig b) i j l →
    ProcessView.Unchanged i (Checked.Execution.traceWith e sig b t) (Checked.Execution.traceWith e sig b l) ∧
      (Checked.Execution.traceWith e sig b l).cpu.GPR[0] = 0

theorem effect (resolve : ProcessPath.Plan) (validate : Validate) (commit : Commit)
    (links : LinksAtCall w e sig b) : EffectFor w e sig b 23 := by
  intro i j t hb cov call nr _ app
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  have domain := links hb (cov.mono app.order) call
  have other : ProcessView.nr (traceWith e sig b) j ≠ 12 :=
    fun h => absurd (nr.symm.trans h) (by decide)
  rw [pre] at nr domain
  rw [sim.state cov] at seen
  obtain ⟨m,le,hit,out⟩ := applied resolve validate commit ent issued nr (sim.covered.mp cov)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) hit) app
  subst m
  have fs := ent.src.resources.tables.boot.fs
  refine ⟨?_,?_,fun mkdir => (other mkdir).elim⟩
  · rw [pre,sim.state cov]
    rcases out with fail | ⟨_,kept,pool,_⟩
    · obtain ⟨fr,pool⟩ := fail.result.2.2.2
      exact (surviveReads fr).delta fs pool
    exact kept.delta fs pool
  rw [pre,sim.state cov]
  rcases out with fail | ⟨zero,_,_,allowed,_⟩
  · left
    have neg := fail.result.2.2.1 trivial
    rwa [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
  right
  simp only [ProcessView.Files.Success,nr]
  exact ⟨congrArg BitVec.toNat zero,allowed domain⟩

theorem historyFor (resolve : ProcessPath.Plan) (validate : Validate) (commit : Commit)
    (safe : ProcessFilePool.SafeReply) (links : LinksAtCall w e sig b)
    (answers : Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b)
    (images : Booted pin w e b → ImageReturns w e sig b) : HistoryFor w e sig b 23 := by
  refine ⟨effect resolve validate commit links,?_,?_⟩
  · dsimp only
    intro i j l hb cov call nr _ lt user
    have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
    obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
    rw [sim.state (cov.mono (Nat.le_of_lt lt))] at nr
    rw [sim.state cov] at user
    obtain ⟨t,le,app,_⟩ := applied resolve validate commit ent issued nr (sim.covered.mp cov)
      lt (.inl user)
    refine ⟨t,?_,physicalApplied sim (cov.mono le) app⟩
    apply Nat.lt_of_le_of_ne le
    intro eq
    subst t
    exact absurd ((app.kernel l app.order (Nat.le_refl l)).symm.trans user) (by decide)
  · dsimp only
    intro i j l hb cov call nr _ next
    have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
    obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono next.order) call
    rw [sim.state (cov.mono (Nat.le_of_lt next.order))] at nr
    have user := next.stop.1
    rw [sim.state cov] at user
    have covered := sim.covered.mp cov
    obtain ⟨t,le,app,fail|ok⟩ := applied resolve validate commit ent issued nr covered
      next.order (.inl user)
    · obtain ⟨m,x,bound,long,answer,ready,reads,_⟩ :=
        savedBeforeUser safe ent issued fail (covered.mono le) le user
      exact ProcessSwitch.fileWordsReturned (answers hb) issued cov next
        ⟨t,m,x,by omega,bound,app,reads,answer.answer.words,ready⟩
    obtain ⟨zero,_,_,_,tail⟩ := ok
    obtain ⟨r,x,tr,rl,atR,post⟩ := tail user
    have jt := app.order
    rcases post with ⟨fresh,reads⟩ | dead
    · obtain ⟨unchanged,rax⟩ := images hb fresh (by omega) rl (Nat.le_of_lt tr) reads cov next
      refine ⟨t,by omega,physicalApplied sim (cov.mono le) app,?_⟩
      rw [sim.state cov,sim.state (cov.mono le)]
      exact ⟨rax.trans zero.symm,unchanged⟩
    have live := ProcessSwitch.nextLive hb cov next r (by omega) rl
    rw [atR] at live
    exact (dead live).elim

theorem history (resolve : ProcessPath.Plan) (validate : Validate) (commit : Commit)
    (safe : ProcessFilePool.SafeReply) (links : ∀ {w e sig b}, LinksAtCall w e sig b)
    (answers : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b)
    (images : ∀ {w e sig b}, Booted pin w e b → ImageReturns w e sig b) : ExecHistory := by
  intro w e sig b
  exact historyFor resolve validate commit safe links answers images

end Kernel.Proofs.Direct.ProcessFiles.Exec
