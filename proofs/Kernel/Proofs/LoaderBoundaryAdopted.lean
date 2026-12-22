import Kernel.Proofs.LoaderBoundarySlotJournal
import Kernel.Proofs.EgressRunMac
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {model b c : PlatformState} {o : StepObs} {P : Check} {Q : Resume.Post}

structure Retained (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  state : traceWith e sig model j = c
  covered : CoveredPrefix e sig model j
  adopted : EgressRun.Adopted w e sig model j
  checks : ∀ k, i ≤ k → k < j → MacLog.Checks w e sig model k
  online : ramReadU32 c.cpu.external MacLog.flag = ramReadU32 b.cpu.external MacLog.flag

theorem Retained.next {d : PlatformState} (h : Retained w e sig model i b j c)
    (hw : valid w) (edge : Edge e sig j c d o)
    (step : RunMac.BeforeStore e (raiseSignal (sig j) c)) :
    Retained w e sig model i b (j+1) d := by
  obtain ⟨atJ,cov,pre,checks,online⟩ := h
  subst c
  obtain ⟨nextCov,atNext,_⟩ := edge.actual rfl cov
  obtain ⟨check,post⟩ := pre.step hw step.cpu step.protect step.skip.bytes
  refine ⟨atNext,nextCov,post,?_,Eq.trans (MacLog.flag_frame ?_) online⟩
  · intro k low high
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ high) with lt | rfl
    · exact checks k low lt
    · exact check
  · intro l
    refine step.cpu.unchangedRead edge pre.history.dma pre.history.bar ?_
      (MacLog.select.empty.mpr (step.skip.flag l))
    intro hit
    unfold NicMemory at hit
    rw [nic_addr hw] at hit
    change DeviceSafe (MacLog.flagAddr l) at hit
    have bounds := MacLog.flag_bss l
    unfold inBSS at bounds
    unfold DeviceSafe at hit
    omega

end Kernel.Proofs.Direct.LoaderBoundary
