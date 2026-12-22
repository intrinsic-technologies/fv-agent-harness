import Harness.Proofs.ProcessToolsFrames

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.ProcessTools
open _root_.JobChannel.Harness Harness.Spec.Headline
open Kernel.Spec.Guarantees.ProcessView (pid)
open Kernel.Spec.Guarantees.ProcessView.Files (Applied)
open Kernel.Spec.Guarantees.Transport (entered)

variable {r : KernelRun} {k i j l h t n : Nat} {f g : Frame}
  {a : Tools.Action} {q : Fin 16}

theorem taken_between (low : j ≤ l) (high : l ≤ h)
    (eq : Pipes.taken r k (h-k) .command = Pipes.taken r k (j-k) .command) :
    Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command := by
  obtain ⟨xs,hxs⟩ := (Pipes.longer (Nat.sub_le_sub_right low k) r k .command).2
  obtain ⟨ys,hys⟩ := (Pipes.longer (Nat.sub_le_sub_right high k) r k .command).2
  rw [eq,← hxs,List.append_assoc] at hys
  have sz := congrArg List.length hys
  simp only [List.length_append] at sz
  have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [← hxs,empty,List.append_nil]

theorem accepted_later (accepted : ToolIO.Accepted r k j i f a) (later : j ≤ l)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command) :
    ToolIO.Accepted r k l i f a := by
  obtain ⟨now,parse,valid,u,low,lt,site,current⟩ := accepted
  exact ⟨current_later now same,parse,valid,u,low,Nat.lt_of_lt_of_le lt later,site,current⟩

theorem fork_issued (accepted : ToolIO.Accepted r k j i f a) (tool : a.tool = .run)
    (fork : (r.state j).cpu.GPR[0] = 22) (ok : Bool) :
    ToolIO.Issued r k j 1 (.direct i ⟨.fork 0,ok⟩) := by
  refine ⟨.inl rfl,⟨f,a,accepted,?_⟩,?_,rfl⟩
  · simp [Workspace.Direct,tool]
  · rw [fork]; rfl

theorem exec_issued (accepted : ToolIO.Accepted r k j i f a) (tool : a.tool = .run)
    (low : k ≤ j) (call : entered Harness.Spec.Runtime.large r.state j 1)
    (fork : (r.state j).cpu.GPR[0] = 22) (applied : Applied r.state j t)
    (positive : (r.state t).cpu.GPR[0].toInt > 0)
    (issued : (r.state t).cpu.GPR[0].toNat = (pid r.state t q).toNat)
    (lt : t < h) (same : pid r.state t q = pid r.state h q)
    (image : ToolIO.ToolsImage r k h q)
    (bytes : Pipes.taken r k (h-k) .command = Pipes.taken r k (j-k) .command)
    (args : ToolIO.Arguments (r.state h) q (.exec Workspace.compiler (Workspace.argv a))) :
    ToolIO.Accepted r k h i f a ∧ ToolIO.RunChild r k h i f a q ∧
      ∀ ok, ToolIO.Issued r k h q (.direct i ⟨.exec Workspace.compiler (Workspace.argv a),ok⟩) := by
  have later := accepted_later accepted (Nat.le_of_lt (Nat.lt_trans applied.order lt)) bytes
  refine ⟨later,⟨args.2.1,image,j,t,low,lt,accepted,call,fork,applied,positive,issued,same⟩,?_⟩
  intro ok
  refine ⟨.inr ⟨_,_,rfl⟩,⟨f,a,later,?_⟩,args⟩
  simp [Workspace.Direct,tool]

end JobChannel.HTTPS.Agent.ProcessTools
