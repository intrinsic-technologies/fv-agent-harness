import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.ProcessOutsideSeek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def ServiceRows : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    (((regRax (traceWith e sig b j).cpu).toNat = 34 ∨ (regRax (traceWith e sig b j).cpu).toNat = 35) ∨
      (regRax (traceWith e sig b j).cpu).toNat = 36) →
    Transport.service KernelLinkMap.pinned (traceWith e sig b) j →
    CoveredPrefix e sig b t → j < t → Cut w e sig b j i t

theorem ofCases
    (read : Row (fun r => r = 0)) (write : Row (fun r => r = 1))
    (readv : Row (fun r => r = 2)) (writev : Row (fun r => r = 3))
    (openFile : Row (fun r => r = 4)) (release : Row (fun r => r = 5 ∨ r = 28))
    (stat : Row (fun r => r = 7 ∨ r = 8 ∨ r = 9)) (chmod : Row (fun r => r = 10))
    (dents : Row (fun r => r = 11)) (mkdir : Row (fun r => r = 12))
    (remove : Row (fun r => r = 13 ∨ r = 14)) (moveName : Row (fun r => r = 15))
    (chdir : Row (fun r => r = 16)) (getcwd : Row (fun r => r = 17))
    (vm : Row (fun r => 18 ≤ r ∧ r ≤ 20)) (arch : Row (fun r => r = 21))
    (fork : Row (fun r => r = 22)) (exec : Row (fun r => r = 23 ∨ r = 25))
    (wait4 : Row (fun r => r = 24)) (kill : Row (fun r => r = 26))
    (pipe : Row (fun r => r = 27)) (fcntl : Row (fun r => r = 29))
    (poll : Row (fun r => r = 30)) (clock : Row (fun r => r = 32))
    (random : Row (fun r => r = 33)) (network : ServiceRows)
    (trap : TrapRow) (sched : Scheduler) : ProcessFiles.OutsideUpdates := by
  refine ofRows ?_ trap sched
  intro w e sig b j i n ip t ent call _ cov lt
  let r := (regRax (traceWith e sig b j).cpu).toNat
  rcases Assembly.Slice.syscallRanges r with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases Nat.eq_zero_or_pos r with zero | pos
    · exact read ent call zero cov lt
    exact write ent call (show r = 1 by omega) cov lt
  · rcases h with rd | wr | po
    · exact readv ent call rd cov lt
    · exact writev ent call wr cov lt
    exact poll ent call po cov lt
  · have numbers : r = 4 ∨ (r = 7 ∨ r = 8 ∨ r = 9) ∨ r = 10 ∨ r = 11 := by omega
    rcases numbers with op | st | mode | ls
    · exact openFile ent call op cov lt
    · exact stat ent call st cov lt
    · exact chmod ent call mode cov lt
    exact dents ent call ls cov lt
  · exact h.elim (fun close => release ent call (.inl close) cov lt)
      (fun seek => seekRow ent call seek cov lt)
  · have numbers : r = 12 ∨ (r = 13 ∨ r = 14) ∨ r = 15 := by omega
    rcases numbers with mk | rm | mv
    · exact mkdir ent call mk cov lt
    · exact remove ent call rm cov lt
    exact moveName ent call mv cov lt
  · exact h.elim (fun cd => chdir ent call cd cov lt) (fun cwd => getcwd ent call cwd cov lt)
  · exact vm ent call h cov lt
  · exact arch ent call h cov lt
  · exact fork ent call h cov lt
  · exact exec ent call (.inl h) cov lt
  · have numbers : r = 24 ∨ r = 25 ∨ r = 26 := by omega
    rcases numbers with wait | leave | signal
    · exact wait4 ent call wait cov lt
    · exact exec ent call (.inr leave) cov lt
    exact kill ent call signal cov lt
  · have numbers : r = 27 ∨ r = 28 ∨ r = 29 := by omega
    rcases numbers with make | dup | flags
    · exact pipe ent call make cov lt
    · exact release ent call (.inr dup) cov lt
    exact fcntl ent call flags cov lt
  · exact getpidRow ent call h cov lt
  · exact h.elim (fun time => clock ent call time cov lt) (fun rand => random ent call rand cov lt)
  · by_cases service : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
    · exact network ent call h service cov lt
    exact ofFilePlan ent lt (refusedPlan ent call (.inr ⟨h,service⟩))
  exact unknownRow ent call h cov lt

end Kernel.Proofs.Direct.ProcessOutside
