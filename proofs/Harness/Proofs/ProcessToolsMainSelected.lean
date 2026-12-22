import Harness.Proofs.ProcessToolsMainCurrent
import Harness.Proofs.ProcessWorkspaceGuardSpec

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call User)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)
open Harness.Proofs.ProcessWorkspace.Guard (Record Reached)
open ToolsShared (CPU)

variable {r : KernelRun} {k j n i u h : Nat} {f : Frame} {a : Tools.Action} {P : RunCondition}
    {who : Attribution} {origin : CPU}

private theorem observe (entry : AtEntry r k n i f a j origin)
    (argv : ArgvWords origin.external) (lo : j ≤ h) (hi : h < k+n)
    (seen : Record r k n i f a origin P h) : Observed P r k n h := by
  obtain ⟨es,s,pc,active,past,accepted,request,issued,safe,extra⟩ := seen
  exact Observed.command entry argv lo hi active past accepted request issued safe extra

theorem AtEntry.selected (entry : AtEntry r k n i f a j origin)
    (argv : ArgvWords origin.external) (owns : CommandIssues r k n who)
    (setup : ChildCalls r k n → Startup r k n) (prior : PriorEntries r k n i)
    (channels : Channels r k j) (le : j ≤ u) (hi : u ≤ k+n)
    (reached : Reached r k n i f a origin P j u) :
    Target P r k n u ∨
    ∃ l t result, j ≤ l ∧ l ≤ u ∧ Active r l 1 t ∧ Channels r k l ∧
      ToolIO.Current r k l i f ∧ ProcessResults.Output origin t result := by
  rcases reached with
      ⟨es,s,active,off,past,_,history⟩ | ⟨l,es,t,result,lower,upper,active,past,_,out,history⟩
  · apply Or.inl
    refine Target.current owns setup prior past.current active.user (.inl ⟨s,active,off⟩) ?_ ?_
    · intro before call
      exact observe entry argv le before (history u le (Nat.lt_succ_self _) before call)
    intro before call endpoint op
    obtain ⟨_,b,_,now,_,_,request,_,safe,_⟩ := history u le (Nat.lt_succ_self _) before call
    rcases op with read | vector
    · exact safe.read read endpoint
    have allowed : ProcessView.nr r.state u ∈ [0,1,4,5,8,10,11,15,22,24,27,30] := by
      rw [ProcessView.nr,now.toSample.rax]
      exact request.number
    rw [vector] at allowed
    exact (by decide : 2 ∉ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat)) allowed
  refine .inr ⟨l,t,result,lower,upper,active,?_,past.current,out⟩
  apply channels.extend (P := P) (Nat.le_trans upper hi)
  intro h lo lt before call
  exact observe entry argv lo before (history h lo lt before call)

end JobChannel.HTTPS.Agent.ProcessTools.Main
