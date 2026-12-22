import Harness.Proofs.ProcessToolsMainFileWalk

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call User)
open Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessWorkRun (ChildCalls)
open Harness.Proofs.ProcessWorkspace (Startup)
open ToolsShared (CPU)

variable {r : KernelRun} {k n j u : Nat} {s w t a x : CPU}
    {who : Attribution} {P : RunCondition}

theorem Starting.walk (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1)
    (invoke : ∀ l b f, l ≤ u → Active r l 1 b → Channels r k l →
      Complete r k l [] b f → (ChildCalls r k n → Startup r k n) → Target P r k n u)
    (lo : k ≤ j) (le : j ≤ u) (flow : Starting r k j s w t a x) :
    Target P r k n u := by
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j s with
  | ind d ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_trans le hi) with step | cut
    · have visit := flow.before.active.user
      rcases flow.step start handler facts.kernel facts.first facts.cov pv facts.files
          motion owns lo step with ⟨miss,stay⟩ | ⟨hit,parent,row,back⟩
      · rcases Nat.eq_or_lt_of_le le with eq | lt
        · subst u
          refine ⟨flow.visit,fun _ call => (miss call).elim,?_⟩
          intro _ away
          apply FinalCut.empty owns
          intro h _ high call
          rcases Nat.lt_trichotomy h j with earlier | same | later
          · exact flow.before.fresh h earlier call
          · subst h
            exact miss call
          · exact away h later high ⟨call.1,call.2.1⟩
        obtain ⟨l,upper,next⟩ := nextTo facts.kernel facts.cov hi visit lt target
        obtain ⟨b,again⟩ := stay l (Nat.le_trans upper hi) next
        have later := next.order
        exact ih (u-l) (by omega) (j := l) (by omega) upper again rfl
      have logged := Recorded.mkdir hit lo flow.before.quiet row
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst u
        have number : ProcessView.nr r.state j = 12 := by
          rw [ProcessView.nr,hit.nr]
          rfl
        exact ⟨flow.visit,fun _ _ => Observed.setup parent (fun _ => by omega) flow.before.quiet,
          fun before away => logged.closed owns before away visit flow.before.quiet
            (fun _ => by omega)⟩
      obtain ⟨l,upper,next⟩ := nextTo facts.kernel facts.cov hi visit lt target
      obtain ⟨b,z,active,prior,empty,path,saved⟩ := back l (Nat.le_trans upper hi) next
      have opened := FileFlow.start saved active prior empty path
      exact opened.walk facts pv motion owns hi target invoke
        (Nat.le_trans lo (Nat.le_of_lt next.order)) upper (logged.away next.order next.away)
    have eq : j = u := by omega
    exact Target.atCut (eq ▸ flow.visit) (by omega)

theorem replayOfCommands (launch : ToolsLaunch) (img : r.world.elfTools = ToolsElf.image)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (motion : Follows r k n 1)
    (invoke : ∀ u, u ≤ k+n → User r.state u 1 →
      ∀ l b f, l ≤ u → Active r l 1 b → Channels r k l →
      Complete r k l [] b f → (ChildCalls r k n → Startup r k n) → Target P r k n u) :
    Replay P r k n := by
  obtain ⟨who,hist,_⟩ := pv.pipes
  have owns := command_issues facts.kernel facts.cov hist
  apply replayOfFirst facts.first
  intro j u lo le hi first target
  obtain ⟨w,t,a,x,pre,saved⟩ := BeforeMkdir.firstSaved launch img facts.first facts.cov
    owns (Nat.le_trans le hi) first
  have flow : Starting r k j (guest r j) w t a x := ⟨pre,saved⟩
  exact flow.walk start handler facts pv motion owns hi target (invoke u hi target) lo le

end JobChannel.HTTPS.Agent.ProcessTools.Main
