import Harness.Proofs.WorkRename.Spec
import Harness.Proofs.ProcessResultsSpec

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.WorkRename
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open Kernel.Spec.Guarantees
open _root_.JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessToolFiles Harness.Proofs.ProcessWorkspace

variable {r : KernelRun} {k n i j : Nat} {a : Tools.Action} {f : Frame} {q : Tools.Path}

abbrev op (a : Tools.Action) (q : Tools.Path) : Workspace.Op :=
  .rename (Workspace.work a.first) (Workspace.work q)

theorem destination (ok : Tools.prepare f = some a) (tool : a.tool = .rename) :
    ∃ q, a.second = some q ∧ (ToolsArgs.outputs a).first.length ≤ 256 ∧
      (ToolsArgs.outputs a).second.length ≤ 256 := by
  have valid := Tools.prepare_safe ok
  have second := valid.second
  rw [ite_eq_left tool] at second
  obtain ⟨q,eq,_,under⟩ := second
  refine ⟨q,eq,?_,?_⟩
  · simpa only [ToolsArgs.outputs,List.length_append,List.length_singleton] using
      Nat.succ_le_succ valid.first.2.1
  · simpa only [ToolsArgs.outputs,eq,Option.map_some,Option.getD_some,List.length_append,
      List.length_singleton] using Nat.succ_le_succ under.1

private theorem reported (r : KernelRun) (j stop : Nat) (a : Tools.Action) (q : Tools.Path) :
    ∃ ok, Reported r j stop ⟨op a q,ok⟩ := by
  by_cases success : ∃ t ≤ stop, ProcessView.Files.Applied r.state j t ∧
      (r.state t).cpu.GPR[0].toNat < 2^63
  · obtain ⟨t,_,applied,small⟩ := success
    refine ⟨true,?_⟩
    intro u _ step
    have same : t = u := by
      rcases Nat.lt_trichotomy t u with lt|eq|gt
      · exact False.elim (step.first t applied.order lt applied.pc)
      · exact eq
      · exact False.elim (applied.first u step.order gt step.pc)
    subst u
    exact ⟨small,fun h => False.elim (by cases h)⟩
  · refine ⟨false,?_⟩
    intro u hi step
    exact ⟨Nat.le_of_not_lt (fun lt => success ⟨u,hi,step,lt⟩),fun h => False.elim (by cases h)⟩

theorem invocation (accepted : ToolIO.Accepted r k j i f a) (tool : a.tool = .rename)
    (eq : a.second = some q) (args : ToolIO.Arguments (r.state j) 1 (op a q))
    (one : rows r k n (i+1) = [(j,1)]) :
    Invocation r k n i a := by
  obtain ⟨ok,answer⟩ := reported r j (k+n) a q
  have direct : Workspace.Direct a (op a q) := by
    simp only [Workspace.Direct,tool]
    exact ⟨q,eq,rfl⟩
  refine ⟨{success := ok},?_⟩
  rw [one]
  simp only [Workspace.invoke,tool,eq,Option.toList_some,List.map_cons,List.map_nil]
  exact .cons ⟨_,rfl,⟨.inl rfl,⟨f,a,accepted,direct⟩,args⟩,trivial,answer⟩ (.nil fun _ => rfl)

theorem fileCall {e : ResultIO.Event} (files : ProcessView.Files.History large r.state k (k+n))
    (lo : k ≤ e.issue) (hi : e.resume ≤ k+n) (call : Call large r.state 1 e.issue)
    (edge : Next r.state 1 e.issue e.resume)
    (args : ToolIO.Arguments (r.state e.issue) 1 (op a q)) :
    ResultIO.FileCall r k e (op a q) := by
  have nr := arguments_number args
  obtain ⟨t,lt,step,value,_⟩ := files.returned 1 _ _ lo hi call nr edge
  refine ⟨args,trivial,t,lt,step,value.symm,?_⟩
  intro good
  have noneg : 0 ≤ (r.state t).cpu.GPR[0].toInt := by rw [← value]; exact good
  exact (files.applied 1 _ _ lo (Nat.le_trans (Nat.le_of_lt lt) hi) call nr step).result.resolve_left
    (Int.not_lt.mpr noneg)

end JobChannel.HTTPS.Agent.WorkRename
