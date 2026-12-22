import Harness.Proofs.WorkRename.Prefix
import Harness.Proofs.ProcessResultsEditLocalSpec

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.WorkRename
open ProcessResults Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Paths DirectVisits Stopped Invocation)

variable {r : KernelRun} {k n i : Nat} {a : Tools.Action}

private theorem before (cut : Stopped r k n i []) : Invocation r k n i a := by
  refine ⟨{},?_⟩
  rw [cut.1]
  exact .nil fun more => False.elim (cut.2 more)

theorem command (visits : DirectVisits r k n) (paths : Paths r k n)
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (format : Edit.RenameReturned) : Rename r k n := by
  intro i f a fetched prepared tool
  rcases visits i f a fetched prepared (by rw [tool]; decide) with
    cut | ⟨live,j,s,session,start,entry⟩
  · exact before cut
  obtain ⟨t,q,h⟩ := issue entry tool
  rcases session.route start h.route with cut | ⟨b,_,trap⟩
  · exact before cut
  have number : ∀ l, b ≤ l → l < k+n → live [] l t →
      Kernel.Spec.Guarantees.ProcessView.Call large r.state 1 l → ToolIO.FileNumber (r.state l) 1 := by
    intro l _ _ here _
    apply Or.inl
    rw [(session.here here).rax,h.trap.nr]
    decide
  rcases session.resume trap (h.request entry) number with
    cut | ⟨l,_,hi,issued,call,pending⟩
  · exact before cut
  have accepted := session.accepted issued
  have args := h.arguments entry paths (session.here issued) accepted call hi
  refine invocation accepted tool h.second args ?_
  rcases pending with cut | ⟨m,v,back,resumed⟩
  · exact cut.1
  obtain ⟨u,path,_,reply,second⟩ := h.returned entry files args back
  obtain ⟨w,formatted,out⟩ := format entry tool h.second reply second
  rcases session.route resumed (path.join formatted) with cut | ⟨_,_,last⟩
  · exact cut.1
  · exact session.finish last out

end JobChannel.HTTPS.Agent.WorkRename
