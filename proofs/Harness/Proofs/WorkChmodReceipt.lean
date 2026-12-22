import Harness.Proofs.WorkChmodSpec

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.WorkChmod
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open Harness.Proofs.ProcessToolFiles Harness.Proofs.ProcessWorkspace
open _root_.JobChannel.Harness

variable {r : KernelRun} {k n i j stop md : Nat} {f : _root_.JobChannel.Harness.Frame} {a : Tools.Action}

private theorem reported (r : KernelRun) (j stop : Nat) (path : Workspace.Name) (md : Nat) :
    ∃ b : Bool, Reported r j stop ⟨.chmod path md,b⟩ := by
  by_cases success : ∃ t ≤ stop, Files.Applied r.state j t ∧ (r.state t).cpu.GPR[0].toNat < 2^63
  · obtain ⟨t,_,applied,good⟩ := success
    refine ⟨true,?_⟩
    intro u _ second
    have eq : u = t := by
      rcases Nat.lt_trichotomy u t with lt | eq | gt
      · exact (applied.first u second.order lt second.pc).elim
      · exact eq
      · exact (second.first t applied.order gt applied.pc).elim
    subst u
    exact ⟨good,by simp⟩
  · refine ⟨false,?_⟩
    intro t le applied
    exact ⟨Nat.le_of_not_lt (fun lt => success ⟨t,le,applied,lt⟩),by simp⟩

theorem beforeIssue (a : Tools.Action) (empty : rows r k n (i+1) = [])
    (last : ¬ (i+1 < (frames r k n).length)) : Invocation r k n i a := by
  refine ⟨{},?_⟩
  rw [empty]
  exact .nil (fun h => (last h).elim)

theorem rejected (tool : a.tool = .chmod) (bad : Workspace.mode a.value = none)
    (empty : rows r k n (i+1) = []) : Invocation r k n i a := by
  refine ⟨{},?_⟩
  rw [empty]
  exact .nil (fun _ => by simp [Workspace.invoke,tool,bad])

theorem issued (tool : a.tool = .chmod) (mode : Workspace.mode a.value = some md)
    (accepted : ToolIO.Accepted r k j i f a)
    (args : Arguments (r.state j) 1 (.chmod (Workspace.work a.first) md))
    (one : rows r k n (i+1) = [(j,1)]) : Invocation r k n i a := by
  obtain ⟨ok,report⟩ := reported r j (k+n) (Workspace.work a.first) md
  let c : Workspace.Choices := { success := ok }
  have eq : Workspace.invoke a c = [⟨.chmod (Workspace.work a.first) md,ok⟩] := by
    simp [Workspace.invoke,tool,mode,c]
  have direct : Workspace.Direct a (.chmod (Workspace.work a.first) md) := by
    unfold Workspace.Direct
    rw [tool]
    exact ⟨md,mode,rfl⟩
  refine ⟨c,?_⟩
  rw [one,eq,List.map_cons,List.map_nil]
  exact .cons ⟨_,rfl,⟨.inl rfl,⟨f,a,accepted,direct⟩,args⟩,True.intro,report⟩
    (.nil (fun _ => rfl))

theorem fileCall {e : ResultIO.Event}
    (history : Files.History large r.state k (k+n))
    (lo : k ≤ e.issue) (hi : e.resume ≤ k+n)
    (call : ProcessView.Call large r.state 1 e.issue)
    (next : ProcessView.Next r.state 1 e.issue e.resume)
    (args : Arguments (r.state e.issue) 1 (.chmod (Workspace.work a.first) md)) :
    ResultIO.FileCall r k e (.chmod (Workspace.work a.first) md) := by
  have number := arguments_number args
  obtain ⟨t,before,applied,returned,_⟩ :=
    history.returned 1 e.issue e.resume lo hi call number next
  refine ⟨args,True.intro,t,before,applied,returned.symm,?_⟩
  intro ok
  unfold ResultIO.Event.code at ok
  rw [returned] at ok
  exact (history.applied 1 e.issue t lo (by omega) call number applied).result.resolve_left
    (Int.not_lt.mpr ok)

end JobChannel.HTTPS.Agent.WorkChmod
