import Kernel.Proofs.ChildCreateRunnable
import Kernel.Proofs.ChildCreatePeerFork
import Kernel.Proofs.ChildCreatePeerRelease

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (GuardBytes)
open ProcessView (link)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {d j t m : Nat} {p q : Fin 16}

theorem workerGuard {a c : Ram} (fr : Frame GuardBytes a c) :
    stateWord c 1 = stateWord a 1 :=
  fr.load (n := 32) ((ProcessRun.role_inside 1 (off := 688) (by decide) (by decide)).mono
    fun _ hp => .inr hp)

variable [Kernel.Proofs.NetworkConfig]

theorem Exclusive.throughApproach (keep : ApproachExclusive)
    (step : ProcessSwitch.Approach w e sig b m x) (run : stateWord x.cpu.external 1 = 1)
    (lo : d < m) (hi : m ≤ j) (cov : CoveredPrefix e sig b j)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (held : Exclusive x q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have silent := fun u (le : m ≤ u) => gap u (Nat.lt_of_lt_of_le lo le)
  have alive := fun u (le : m ≤ u) => live u (Nat.le_trans (Nat.le_of_lt lo) le)
  exact ⟨approachReady step run hi cov user silent alive,
    keep step run hi cov user silent alive q held⟩

theorem Exclusive.peerAnswer (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat ∈ [5,22,28])
    (app : ProcessView.Files.Applied (Checked.Execution.traceWith e sig b) d t)
    (tm : t < m) (hi : m ≤ j)
    (tables : Frame FsRun.TableBytes (Checked.Execution.traceWith e sig b t).cpu.external
      x.cpu.external)
    (step : ProcessSwitch.Approach w e sig b m x) (run : stateWord x.cpu.external 1 = 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have ct := cov.mono (Nat.le_trans (Nat.le_of_lt tm) hi)
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  have atT := ProcessFiles.physicalApplied sim ct app
  have held : Exclusive (traceWith e sig b t) q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at nr
    rcases nr with num | num | num
    · exact Exclusive.closeApplied hb ct call num atT other old
    · exact Exclusive.forkApplied hb ct call num atT other old
    exact Exclusive.dupApplied hb ct call num atT other old
  rw [sim.state ct] at held
  exact Exclusive.throughApproach keep step run (Nat.lt_trans app.order tm) hi cov user gap live
    (held.tables tables)

end Kernel.Proofs.Direct.ChildCreate
