import Harness.Proofs.ProcessWorkspaceGuardCall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.Guard
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open ProcessTools (RunCondition GuardSession RunSession)

variable {r : KernelRun} {k n i j u : Nat} {f : Frame} {a : Tools.Action}
  {origin : CPU} {P : RunCondition}

theorem directSession (w : Walk r k n u)
    (more : ¬ Inside r k n i f a origin P j u) (direct : a.tool ≠ .run) :
    GuardSession r k n i f a (Here r k n i f a origin P j u) where
  past := fun {_ _ _} v => v.past
  accepted := fun {_ _ _} v => v.accepted
  bound := fun {_ _ _} v => Nat.le_trans v.bound w.high
  active := fun {_ _ _} v => v.active
  route := fun {_ _ _ _} v path => v.route w more path
  resume := by
    intro es h s pc v req check
    exact v.resume w more req fun b lo hi atB call =>
      ⟨check b lo hi atB call,fun run => (direct run).elim⟩

theorem runSession (w : Walk r k n u)
    (more : ¬ Inside r k n i f a origin P j u) :
    RunSession P r k n i f a origin (Here r k n i f a origin P j u) where
  past := fun {_ _ _} v => v.past
  accepted := fun {_ _ _} v => v.accepted
  bound := fun {_ _ _} v => Nat.le_trans v.bound w.high
  active := fun {_ _ _} v => v.active
  route := fun {_ _ _ _} v path => v.route w more path
  resume := by
    intro es h s pc v req check
    apply v.resume w more req
    intro b lo hi atB call
    obtain ⟨safe,facts⟩ := check b lo hi atB call
    exact ⟨safe,fun _ => facts⟩

theorem simulate : Simulation := by
  intro P r k n i f a origin j u kernel cov pv follows direct run lo hi user active past
    accepted entry argv
  by_cases inside : Inside r k n i f a origin P j u
  · exact .inl inside
  have w : Walk r k n u := ⟨kernel,cov,pv,follows,hi,user⟩
  have initial : Here r k n i f a origin P j u [] j origin :=
    ⟨Nat.le_refl _,lo,active,past,accepted,fun _ le lt => (Nat.not_lt.mpr le lt).elim⟩
  have complete : ∃ es l t result, j ≤ l ∧ Here r k n i f a origin P j u es l t ∧
      ProcessResults.Output origin t result := by
    by_cases isRun : a.tool = .run
    · exact run (runSession w inside) isRun initial entry argv
    exact direct a.tool isRun (directSession w inside isRun) rfl initial entry
  obtain ⟨es,l,t,result,le,atL,out⟩ := complete
  exact .inr ⟨l,es,t,result,le,atL.bound,atL.active,atL.past,atL.accepted,out,atL.history⟩

end Harness.Proofs.ProcessWorkspace.Guard
