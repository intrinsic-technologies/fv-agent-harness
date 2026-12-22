import Harness.Proofs.WorkStatSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.WorkStat
open Kernel.Spec.Guarantees.ProcessView
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {r : KernelRun} {k n i j stop : Nat} {a : Tools.Action} {f : Frame}

private theorem unique {t u : Nat} (ht : Files.Applied r.state j t)
    (hu : Files.Applied r.state j u) : t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · exact False.elim (hu.first t ht.order lt ht.pc)
  · exact eq
  · exact False.elim (ht.first u hu.order gt hu.pc)

theorem reported (r : KernelRun) (j stop : Nat) (path : Workspace.Name) :
    ∃ ok, Reported r j stop ⟨.stat path, ok⟩ := by
  by_cases done : ∃ t ≤ stop, Files.Applied r.state j t
  · obtain ⟨t,_,applied⟩ := done
    refine ⟨decide ((r.state t).cpu.GPR[0].toNat < 2^63), ?_⟩
    intro u _ app
    obtain rfl := unique applied app
    constructor
    · simp only [KernelRamfs.ResultAt, decide_eq_true_eq]
      split <;> omega
    · intro h
      contradiction
  · exact ⟨false,fun t le app => False.elim (done ⟨t,le,app⟩)⟩

theorem pending (empty : rows r k n (i+1) = [])
    (last : ¬ i+1 < (ToolIO.frames r k n).length) : Invocation r k n i a := by
  refine ⟨{},?_⟩
  rw [empty]
  exact .nil (fun h => False.elim (last h))

theorem issued (tool : a.tool = .stat) (accepted : ToolIO.Accepted r k j i f a)
    (args : ToolIO.Arguments (r.state j) 1 (.stat (Workspace.work a.first)))
    (one : rows r k n (i+1) = [(j,1)]) : Invocation r k n i a := by
  obtain ⟨ok,res⟩ := reported r j (k+n) (Workspace.work a.first)
  refine ⟨{success := ok},?_⟩
  rw [one]
  simp only [Workspace.invoke, tool, List.map_cons, List.map_nil]
  refine .cons ⟨_,rfl,?_,trivial,res⟩ (.nil (fun _ => rfl))
  exact ⟨.inl rfl,⟨f,a,accepted,by simp [Workspace.Direct, tool]⟩,args⟩

end JobChannel.HTTPS.Agent.WorkStat
