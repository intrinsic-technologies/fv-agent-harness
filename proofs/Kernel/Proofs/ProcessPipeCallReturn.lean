import Kernel.Proofs.ProcessPipeCallBoundary
import Kernel.Proofs.ProcessPipeFreshReceipt
import Kernel.Proofs.PipeRetryHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l : Nat} {p : Rings.Pipe} {i : Slot} {wr : Bool}
local notation "run" => traceWith e sig b

theorem scalarIssue (boot : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (start : k ≤ j) (call : Call pin run i j) (number : nr run j = scalar wr)
    (endpoint : Endpoint run i j p wr) : ScalarIssue run k i j p wr := by
  have user : User run j i := ⟨call.1,call.2.1⟩
  exact ⟨start,call,number,endpoint,physicalOwner boot cov user endpoint,
    (ProcessBoundary.ready boot cov user).slot.image.slots i,ProcessBoundary.backed boot cov user⟩

theorem returnedAttempt (fresh : FreshScalar) (retry : PipeRetry.ScalarRetry)
    (answer : ProcessSwitch.AnswerReturns w e sig b)
    (boot : Booted pin w e b) (first : FirstUser run k) (cov : CoveredPrefix e sig b l)
    (next : Next run i j l) (issue : ScalarIssue run k i j p wr) :
    ∃ u r, AttemptResult run k i j u r l p wr := by
  obtain ⟨entry,_,_,call⟩ := ProcessBoundary.issued boot (cov.mono next.order) issue.call
  rcases fresh entry call first cov next.order issue with complete | cut
  · obtain ⟨u,r,m,a,ur,rm,ml,path,finish⟩ := complete
    have jm := Nat.lt_trans (Nat.lt_trans path.entry.before ur) rm
    rcases finish with ⟨_,⟨park,waiting,_⟩,_⟩ | ⟨_,ready,waiting,out⟩
    · obtain ⟨v,d,_,_,_,_,_,_,_,res⟩ := retry park waiting jm ml first cov next issue
      exact ⟨v,d,res⟩
    exact ⟨u,r,out next (freshAttemptReturn answer waiting ready jm rm ml cov next)⟩
  exact (cut.1 next.stop.1).elim

end Kernel.Proofs.Direct.ProcessPipeCall
