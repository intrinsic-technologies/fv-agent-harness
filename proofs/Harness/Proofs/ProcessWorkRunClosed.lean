import Harness.Proofs.ProcessWorkRunBody
import Harness.Proofs.ProcessWorkRunOnward

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees
open ProcessView (Attribution)
open Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PartialPump)
open ProcessTools (RunProof)

variable {r : KernelRun} {k n : Nat}

theorem betweenPipes (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : ProcessTools.Follows r k n 1)
    (owns : ∃ who : Attribution, ProcessTools.CommandIssues r k n who)
    (user : FirstUser r.state k) (files : ProcessView.Files.History large r.state k (k+n))
    (allocate : Capture.Allocate r k n) (retained : Capture.PendingRetention r k n)
    (drain : PartialPump r k n) (proof : RunProof Observed r k n) : BetweenPipes r k n := by
  intro h l j lo hi bound call nr next ok target later free
  have before := Nat.lt_of_lt_of_le next.order hi
  obtain ⟨i,f,a,origin,es,s,record⟩ := proof h lo (Nat.lt_trans before bound) call
    (.inl (by rw [nr]; decide))
  obtain ⟨rfl,pipe⟩ := record.facts.pipe nr
  have walk : Walk r k n j := ⟨kernel,cov,pv,follow,owns,bound,target⟩
  exact walk.release later user retained files allocate drain record.run record.entry
    ⟨record.past,record.active,Nat.le_of_lt before⟩ pipe record.issue next hi ok free

open ProcessWorkspace (AfterStart ForPrefix PipeClosed)

theorem closedForPrefix {forms : ProcessTools.Forms} (kernel : Kernel)
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (files : AfterStart fun r k n => ProcessView.Files.History large r.state k (k+n))
    (allocate : Capture.AtCuts Capture.Allocate) (retained : Capture.AtCuts Capture.PendingRetention)
    (drain : Capture.AtCuts PartialPump) (proof : ForPrefix (RunProof Observed)) :
    ForPrefix PipeClosed := by
  intro r ed pin k n user cov prior two
  have pv := view r ed pin k n user cov
  obtain ⟨who,hist,_⟩ := pv.pipes
  exact betweenPipes kernel cov pv (ProcessTools.follows_pinned kernel cov pv sim sites)
    ⟨who,ProcessTools.command_issues kernel cov hist⟩ user (files r ed pin k n user cov)
    (fromCuts allocate r ed pin k n user cov) (fromCuts retained r ed pin k n user cov)
    (fromCuts drain r ed pin k n user cov) (proof r ed pin k n user cov prior two)

end Harness.Proofs.ProcessWorkRun
