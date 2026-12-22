import Harness.Proofs.WorkStatReceipts
import Harness.Proofs.WorkStatReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.WorkStat
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace (Paths DirectVisits)

variable {r : KernelRun} {k n : Nat}

theorem call (paths : Paths r k n)
    (hist : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n)) :
    ProcessResults.Stat.Call r k n := by
  intro i f a live j s session tool active ent
  obtain ⟨t,start⟩ := trap ent tool
  obtain ⟨m,jm,atTrap⟩ := session.route active start.route
  obtain ⟨e,u,me,before,resume,after⟩ := session.resume atTrap start.request
  have args := start.args ent paths (session.accepted before) resume.before resume.call
    (Nat.lt_of_lt_of_le resume.next.order resume.hi)
  obtain ⟨v,route,_,ret⟩ := start.returned ent hist args resume
  obtain ⟨l,el,done⟩ := session.route after route
  exact ⟨e,l,v,Nat.le_trans jm (Nat.le_trans me (Nat.le_trans (Nat.le_of_lt resume.next.order) el)),done,ret⟩

theorem calls (visits : DirectVisits r k n) (paths : Paths r k n)
    (hist : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (format : ProcessResults.Stat.Format) :
    Calls r k n := by
  intro i f a occur prepare tool
  rcases visits i f a occur prepare (by rw [tool]; decide) with
    cut | ⟨live,j,s,session,active,ent⟩
  · exact pending cut.1 cut.2
  obtain ⟨t,start⟩ := trap ent tool
  rcases session.route active start.route with cut | ⟨m,_,atTrap⟩
  · exact pending cut.1 cut.2
  have number : ∀ h, m ≤ h → h < k+n → live [] h t →
      Kernel.Spec.Guarantees.ProcessView.Call large r.state 1 h →
      ToolIO.FileNumber (r.state h) 1 := by
    intro h _ _ sampled _
    exact start.fileNumber (session.here sampled)
  rcases session.resume atTrap start.request number with cut | ⟨h,_,bound,before,entry,rest⟩
  · exact pending cut.1 cut.2
  have accepted := session.accepted before
  have args := start.args ent paths accepted (session.here before) entry bound
  apply issued tool accepted args
  rcases rest with cut | ⟨l,u,resume,after⟩
  · exact cut.1
  obtain ⟨v,route,_,ret⟩ := start.returned ent hist args resume
  obtain ⟨w,_,endRoute,_,out⟩ := format tool ent ret
  rcases session.route after (route.join endRoute) with cut | ⟨_,_,done⟩
  · exact cut.1
  exact session.finish done out

end JobChannel.HTTPS.Agent.WorkStat
