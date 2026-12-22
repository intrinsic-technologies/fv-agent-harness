import Kernel.Proofs.BlockedOriginOther
import Kernel.Proofs.BlockedOriginScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j d : Nat} {v : Slot}

theorem OtherCut.carry (cut : OtherCut w e sig b v j d)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j v)
    (inside : BlockFrame.Interior (traceWith e sig b) j d) :
    ∃ l y, j < l ∧ l ≤ d ∧ Approach w e sig b l y ∧
      ∀ i, BlockedIO y i → Carried w e sig b i j (traceWith e sig b j) l y := by
  obtain ⟨l,y,jl,ld,arrive,frames,quiet⟩ := cut
  have start : User (traceWith e sig b) j v :=
    ⟨entry.src.user.cpu.ready.slot.user.cpl,entry.src.user.cpu.ready.slot.active⟩
  have one : RowSpan (traceWith e sig b) j (j+1) := by
    intro t lo hi
    have eq : t = j := by omega
    subst t
    apply entry.log.frame.mono
    intro q hp
    refine FsRun.Records.user_stable ?_ v
    unfold FsRun.Records
    unfold ProcessRings.RowByte at hp
    omega
  refine ⟨l,y,jl,ld,arrive,?_⟩
  intro i blocked
  obtain ⟨other,words,reads⟩ := frames i blocked
  apply Carried.ofPeer blocked other start (Nat.le_of_lt jl)
    (fun r lo hi => inside r lo (Nat.lt_of_lt_of_le hi ld)) words reads
  intro k p wr r xs first jr rl event
  rcases Nat.eq_or_lt_of_le jr with rfl | after
  · exact (one.noCommit entry.here.boot entry.here.covered (Nat.le_refl _)
      (Nat.lt_succ_self _) event).elim
  exact (quiet r after rl k p wr xs first event).elim

theorem otherBoundOfGroups
    (paths : OtherCalls (fun n => n = 4 ∨ 8 ≤ n ∧ n ≤ 17))
    (files : OtherCalls (fun n => (5 ≤ n ∧ n ≤ 7) ∨ (27 ≤ n ∧ n ≤ 29)))
    (vm : OtherCalls (fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23))
    (waits : OtherCalls (fun n => n = 24 ∨ n = 30))
    (net : OtherCalls (fun n => 32 ≤ n ∧ n ≤ 36))
    (rest : OtherCalls (fun n => n = 22 ∨ n = 25 ∨ n = 26 ∨ n = 31 ∨ 37 ≤ n))
    (fault : OtherFault) : OtherBound := by
  intro w e sig b j v d visit kind lt inside bound
  obtain ⟨entry,why⟩ := visit
  suffices OtherCut w e sig b v j d from this.carry entry inside
  rcases kind with large | trap
  · rcases why with ⟨n,ip,call⟩ | trap
    · let num := nr (traceWith e sig b) j
      have cases : (num = 4 ∨ 8 ≤ num ∧ num ≤ 17) ∨
          ((5 ≤ num ∧ num ≤ 7) ∨ (27 ≤ num ∧ num ≤ 29)) ∨
          ((18 ≤ num ∧ num ≤ 21) ∨ num = 23) ∨ (num = 24 ∨ num = 30) ∨
          (32 ≤ num ∧ num ≤ 36) ∨ (num = 22 ∨ num = 25 ∨ num = 26 ∨ num = 31 ∨ 37 ≤ num) := by
        unfold num
        omega
      rcases cases with h | h | h | h | h | h
      · exact paths entry call h lt inside bound
      · exact files entry call h lt inside bound
      · exact vm entry call h lt inside bound
      · exact waits entry call h lt inside bound
      · exact net entry call h lt inside bound
      exact rest entry call h lt inside bound
    exact fault entry trap lt inside bound
  exact fault entry trap lt inside bound

end Kernel.Proofs.Direct.PipeRetry
