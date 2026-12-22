import Harness.Proofs.HighProjectSpec
import Harness.Proofs.HighProjectRoot
import Harness.Proofs.HighProjectSetup
import Harness.Proofs.HighProjectLoop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open Projection (rootModel Spans projectIndex)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness

theorem projectionBranch : ProjectionBranch := by
  intro exit unpack memo strcmp one
  intro σ _ _ _ _ _ _ _ _ s t raw tab chunks p spans safe walk
  have root := Project.checked exit unpack memo strcmp p spans safe walk
  unfold Project.CheckedRoot at root
  cases out : Projection.output tab rootModel with
  | none =>
    rw [out] at root
    rw [Projected,Projection.project,show Projection.output tab (Controller.owner .primeCounting).model = none from out]
    exact root
  | some pair =>
    obtain ⟨a,seen⟩ := pair
    rw [out] at root
    obtain ⟨v,pv,chains,cert⟩ := root
    have chain : Spans v.external tab raw chunks := by
      intro i items result
      have eq := projectIndex out result
      subst i
      exact chains a items pv.pos pv.live result
    obtain ⟨b,pb,data,rows⟩ := Project.locateArray pv chain safe cert
    obtain ⟨c,pc⟩ := Project.initBatch pb data rows
    have start := Project.first exit pc
    change Projection.output tab (Controller.owner .primeCounting).model = some (a,seen) at out
    split at start
    · next ok =>
      obtain ⟨d,pd⟩ := start
      obtain ⟨u,pu,h⟩ := Project.enter pd p.constants ok
      apply Project.loop_run exit one (fuel := 128) pu h (by omega) ok rfl p.input
      rw [Projection.project,out]
      simp only [bind,Option.bind_some,guard,ite_eq_left ok]
      rfl
    · next bad =>
      rw [Projected,Projection.project,out]
      simp only [bind,Option.bind_some,guard,ite_eq_right bad]
      exact start

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
