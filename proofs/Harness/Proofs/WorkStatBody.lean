import Harness.Proofs.WorkStatGuardSpec
import Harness.Proofs.ProcessResultsStatGuardSpec
import Harness.Proofs.ProcessToolsGuardSession

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.WorkStat
open Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView (nr Call)
open Harness.Proofs.ProcessWorkspace (Paths)
open ProcessTools (SafeRequest GuardedBody)

variable {r : KernelRun} {k n : Nat}

theorem body (guard : GuardedStat r k n) (paths : Paths r k n)
    (hist : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (format : ProcessResults.Stat.GuardedFormat) :
    GuardedBody r k n .stat := by
  intro i f a live j s session tool active ent
  obtain ⟨t,start⟩ := guard.enter ent tool
  obtain ⟨m,jm,atTrap⟩ := session.route active start.guard
  have safe : ∀ h, m ≤ h → h < k+n → live [] h t → Call large r.state 1 h →
      SafeRequest r h a := by
    intro h _ _ visit _
    have number : nr r.state h = 8 := by
      rw [nr,(session.active visit).toSample.rax,start.nr] <;> rfl
    constructor <;> intro bad <;> omega
  obtain ⟨e,u,me,before,resume,after⟩ := session.resume atTrap start.request safe
  have args := guard.arguments start ent paths (session.accepted before) resume.before
    resume.call (Nat.lt_of_lt_of_le resume.next.order resume.hi)
  obtain ⟨v,_,back,ret⟩ := guard.returned start ent hist args resume
  obtain ⟨w,obs,finish,_,out⟩ := format tool ent ret
  obtain ⟨l,el,done⟩ := session.route after (back.join finish)
  exact ⟨[e],l,w,Harness.Spec.Headline.ResultIO.formatted a obs,Nat.le_trans jm
    (Nat.le_trans me (Nat.le_trans (Nat.le_of_lt resume.next.order) el)),done,out⟩

end JobChannel.HTTPS.Agent.WorkStat
