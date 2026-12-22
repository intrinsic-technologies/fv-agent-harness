import Kernel.Proofs.ProcessPipeCallSleepCut
import Kernel.Proofs.ProcessPipeCallReturn

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ProcessSwitch
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Slot} {ip : Addr} {k j n d : Nat}
  {p : Rings.Pipe} {wr : Bool}
local notation "run" => traceWith e sig b
local notation "checked" => Checked.Execution.traceWith e sig b

private theorem initial {s : TraceStates} (user : (s j).cpu.CPL = 3) :
    ∃ k, FirstUser s k := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases earlier : ∃ t < j, (s t).cpu.CPL = 3
    · obtain ⟨t,lt,atT⟩ := earlier
      exact ih t lt atT
    exact ⟨j,user,fun t lt eq => earlier ⟨t,lt,eq⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem scalarInput (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (small : nr checked j < 2)
    (cov : CoveredPrefix e sig b (j+1)) :
    Call pin run i j ∧ ∃ dir, nr run j = scalar dir := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay entry.start.boot
  have eq := sim.state (cov.mono (Nat.le_succ j))
  constructor
  · unfold Call Transport.entered
    rw [eq,sim.state cov]
    exact call.start.origin.entered
  have low : nr run j < 2 := by unfold nr; rw [eq]; exact small
  by_cases z : nr run j = 0
  · exact ⟨false,z⟩
  exact ⟨true,show nr run j = 1 by omega⟩

theorem StrongFreshSchedule.cut (first : FirstUser run k)
    (issue : ScalarIssue run k i j p wr)
    (h : StrongFreshSchedule w e sig b k j i ip p wr d) :
    ∃ m a, j < m ∧ m ≤ d ∧ ScalarHandoff w e sig b i j ip m a := by
  obtain ⟨u,r,m,a,ur,rm,md,path,peers,finish⟩ := h
  refine ⟨m,a,Nat.lt_trans path.entry.before (Nat.lt_trans ur rm),md,
    ScalarHandoff.selected first issue path peers ?_⟩
  rcases finish with ⟨_,park,none⟩ | ⟨_,ready,_⟩
  · exact .inl ⟨park,none⟩
  exact .inr ⟨_,ready⟩

theorem scalarUserCut (fresh : StrongFreshScalar) (other : StrongUnselectedFresh)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip) (small : nr checked j < 2) (lt : j < d)
    (cov : CoveredPrefix e sig b d) (user : (run d).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ d ∧ ScalarHandoff w e sig b i j ip m a := by
  obtain ⟨call,dir,number⟩ := scalarInput entry issued small (cov.mono lt)
  obtain ⟨first,start⟩ := initial (s := run) (j := j) call.1
  by_cases selected : ∃ q, Endpoint run i j q dir
  · obtain ⟨q,endpoint⟩ := selected
    have lo : first ≤ j := Nat.le_of_not_lt fun h => start.2 j h call.1
    have issue := scalarIssue entry.start.boot (cov.mono (Nat.le_of_lt lt)) lo call number endpoint
    rcases fresh entry issued start cov lt issue with schedule | cut
    · exact StrongFreshSchedule.cut start issue schedule
    exact (cut.1 user).elim
  rcases other entry issued start cov lt number (fun q h => selected ⟨q,h⟩) with
    ⟨m,a,jm,md,quiet,peers,stop⟩ | cut
  · exact ⟨m,a,jm,md,ScalarHandoff.unselected start quiet peers stop⟩
  exact (cut.1 user).elim

theorem scalarImageCalls (fresh : StrongFreshScalar) (other : StrongUnselectedFresh) :
    ImageCalls (fun n => n < 2) := by
  intro w e sig b j i n ip d v entry issued small ne lt cov user _
  have sim : Refinement.Match e sig b := ProcessBoundary.replay entry.start.boot
  have pub := sim.covered.mpr cov
  obtain ⟨m,a,jm,md,cut⟩ := scalarUserCut fresh other entry issued small lt pub
    (by rw [sim.state pub]; exact user)
  exact cut.image (sim.state (pub.mono (Nat.le_of_lt lt))) ne jm md

end Kernel.Proofs.Direct.ProcessPipeCall
