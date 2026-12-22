import Kernel.Proofs.BlockedOriginBeforeSpec
import Kernel.Proofs.ProcessRingsUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k r n : Nat} {p : Rings.Pipe}

private theorem traceLive (boot : Booted pin w e b)
    (covered : Execution.CoveredPrefix e sig b (k+n))
    (live : Rings.live (Execution.traceWith e sig b) k p n) :
    Rings.live (traceWith e sig b) k p n := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    refine ⟨ih (covered.mono (by omega)) live.1,?_⟩
    have alloc := live.2
    unfold Rings.allocated at alloc
    rw [(ProcessBoundary.replay (sig := sig) boot).state covered] at alloc
    exact alloc

theorem KeepsCount.noTransfer (kept : KeepsCount (traceWith e sig b) r)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (r+1))
    {wr : Bool} {xs : List UInt8} (first : FirstUser (Execution.traceWith e sig b) k) :
    ¬ Commit (Execution.traceWith e sig b) k r p wr xs := by
  intro event
  have sim := ProcessBoundary.replay (sig := sig) boot
  have cover := sim.covered.mpr cov
  have kr := event.1
  have eq : k + (r-k) = r := by omega
  have later : k + (r-k+1) = r+1 := by omega
  have atK := first.1
  rw [sim.state (cover.mono (by omega : k ≤ r+1))] at atK
  have live := traceLive boot (cover.mono (Nat.le_of_eq later)) (changed event.2).1
  have cnt := kept k (r-k) eq atK p live
  have diff := (changed event.2).2
  rw [eq,later] at diff
  unfold Rings.count at diff
  rw [sim.state (cover.mono (Nat.le_succ r)),sim.state cover] at diff
  exact diff cnt.symm

theorem beforeBound : BeforeBound := by
  intro w e sig b d k x n P R bound boot plan keep actual cov le
  have quiet {l y} (path : Span e sig P k x l y) :
      NoTransfer (Execution.traceWith e sig b) k l := by
    obtain ⟨cover,_,steps⟩ := path.traced actual cov
    intro r kr rl a p wr xs first
    exact (keep r kr (steps r kr rl)).2.noTransfer boot (cover.mono rl) first
  have early {l y} (path : Span e sig P k x l y) : l ≤ d := by
    apply Nat.le_of_not_lt
    intro later
    cases bound with
    | user _ here =>
      have priv := (keep d le ((path.traced actual cov).2.2 d le later)).1
      exact absurd (priv.symm.trans here) (by decide)
    | change first _ event _ =>
      exact quiet path d le later _ _ _ _ first event
  rcases plan.until (Nat.le_succ_of_le le) with ⟨l,y,path,lo,_,out⟩ | ⟨y,path⟩
  · exact ⟨l,y,lo,early path,path,(path.traced actual cov).2.1,quiet path,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem KeepsCount.ofFiles {s : TraceStates}
    (fr : Frame Registry.fileBytes (s r).cpu.external (s (r+1)).cpu.external) :
    KeepsCount s r := by
  intro k n eq user p live
  refine (ProcessRings.quiet_of_frame (s := s) (t := r) (p := p) ?_).cnt
  apply fr.mono
  intro q hp
  unfold ProcessRings.RowByte at hp
  exact .inr ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.PipeRetry
