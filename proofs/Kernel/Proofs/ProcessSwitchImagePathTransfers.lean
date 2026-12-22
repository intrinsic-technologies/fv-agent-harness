import Kernel.Proofs.ProcessSwitchImagePathCalls
import Kernel.Proofs.ProcessSwitchImagePathBound
import Kernel.Proofs.ProcessPipeCallOnce
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

def PathCounts : Prop :=
  ∀ {w e sig i r o} {s : TraceStates}, valid w → Path.Step w e sig i r (s r) (s (r+1)) o →
    ∀ p, Rings.count s (r+1) p = Rings.count s r p

private theorem noCommit (counts : PathCounts)
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i : Fin 16} {r k : Nat} {p : Rings.Pipe} {wr : Bool} {xs : List UInt8}
    (hb : Booted pin w e b) (cov : Execution.CoveredPrefix e sig b (r+1))
    (hit : Path.Step w e sig i r (traceWith e sig b r) (traceWith e sig b (r+1)) (obsWith e sig b r)) :
    ¬ Commit (Execution.traceWith e sig b) k r p wr xs := by
  intro event
  have sim := ProcessBoundary.replay (sig := sig) hb
  apply ProcessPipeCall.commitChanged event
  have keep := counts (s := traceWith e sig b) hb.1 hit p
  unfold Rings.count at keep ⊢
  rw [sim.state cov,sim.state (cov.mono (Nat.le_succ r))]
  exact keep

theorem pathBoundOfCounts (counts : PathCounts) : PathBound := by
  intro w e sig b j i n ip d entry call nr lt _ bound
  have stop : Path.Stop w e sig b i d := by
    intro hit
    cases bound with
    | user _ user => exact absurd ((hit.priv entry.here.boot.1).symm.trans user) (by decide)
    | change _ cov event _ => exact noCommit counts entry.here.boot cov hit event
  obtain ⟨l,y,r,lo,hi,ready,path,_,held⟩ :=
    Path.route (regRax (traceWith e sig b j).cpu) nr entry call rfl lt stop
  refine ⟨l,y,lo,hi,approachAnswer ready,?_,?_⟩
  · intro v blocked
    have ne : v ≠ i := by
      rintro rfl
      exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
    exact ⟨ne,(held v ne).mono fun _ hp => hp.held,Path.reads entry path ne (held v ne)⟩
  intro t jt tl k p wr xs _
  obtain ⟨cov,_,ticks⟩ := path.traced (b₀ := b) rfl entry.here.covered
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  exact noCommit counts entry.here.boot ((sim.covered.mpr cov).mono tl) (ticks t jt tl)

end Kernel.Proofs.Direct.PipeRetry
