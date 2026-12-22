import Harness.Proofs.ProcessWorkRunSpec
import Harness.Proofs.ProcessToolsAccepted
import Kernel.Proofs.ProcessFilesResult

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessWorkRun

open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Proofs.Direct.ProcessFiles (unique)

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n i j h t stop : Nat} {p : Fin 16}
    {a : Tools.Action} {f : Frame}

structure ForkAt (r : KernelRun) (k i : Nat) (f : Frame) (a : Tools.Action) (j : Nat) : Prop where
  low : k ≤ j
  accepted : Accepted r k j i f a
  tool : a.tool = .run
  call : Call Spec.Runtime.large r.state 1 j
  nr : (r.state j).cpu.GPR[0] = 22

structure ExecAt (r : KernelRun) (k j h : Nat) (p : Fin 16) (a : Tools.Action) : Prop where
  call : Call Spec.Runtime.large r.state p h
  image : ToolsImage r k h p
  same : Pipes.taken r k (h-k) .command = Pipes.taken r k (j-k) .command
  birth : ∃ t, Files.Applied r.state j t ∧ 0 < (r.state t).cpu.GPR[0].toInt ∧
    (r.state t).cpu.GPR[0].toNat = (pid r.state t p).toNat ∧
    t < h ∧ pid r.state t p = pid r.state h p
  args : Arguments (r.state h) p (.exec Workspace.compiler (Workspace.argv a))
  first : ∀ t, Files.Applied r.state j t →
    Transport.live link (r.state t) p ∧
    ∀ u, t < u → u < h → Call Spec.Runtime.large r.state p u → (r.state u).cpu.GPR[0] ≠ 23

theorem ForkAt.child (parent : ForkAt r k i f a j) (child : ExecAt r k j h p a) :
    Accepted r k h i f a ∧ RunChild r k h i f a p ∧
      ∀ ok, Issued r k h p (.direct i ⟨.exec Workspace.compiler (Workspace.argv a),ok⟩) := by
  obtain ⟨_,pub,positive,id,lt,same⟩ := child.birth
  exact ProcessTools.exec_issued parent.accepted parent.tool parent.low parent.call parent.nr
    pub positive id lt same child.image child.same child.args

private theorem positiveLow {v : BitVec 64} (pos : 0 < v.toInt) : v.toNat < 2^63 := by
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond] at pos
  split at pos <;> omega

private theorem negativeHigh {v : BitVec 64} (neg : v.toInt < 0) : 2^63 ≤ v.toNat := by
  rw [BitVec.toInt_eq_toNat_cond] at neg
  split at neg <;> omega

theorem ForkAt.success (parent : ForkAt r k i f a j)
    (pub : Files.Applied r.state j t) (good : 0 < (r.state t).cpu.GPR[0].toInt) :
    Receipt r k stop (j,1) (.direct i ⟨.fork 0,true⟩) := by
  refine ⟨_,rfl,ProcessTools.fork_issued parent.accepted parent.tool parent.nr true,
    True.intro,?_⟩
  intro u _ hu
  have eq := unique pub hu
  subst u
  refine ⟨?_,by simp⟩
  change (r.state t).cpu.GPR[0].toNat < 2^63
  exact positiveLow good

theorem ForkAt.receipt (parent : ForkAt r k i f a j) (stop : Nat) :
    ∃ ok, Receipt r k stop (j,1) (.direct i ⟨.fork 0,ok⟩) := by
  by_cases ok : ∃ t ≤ stop, Files.Applied r.state j t ∧ (r.state t).cpu.GPR[0].toNat < 2^63
  · obtain ⟨t,_,pub,small⟩ := ok
    refine ⟨true,_,rfl,ProcessTools.fork_issued parent.accepted parent.tool parent.nr true,
      True.intro,?_⟩
    intro u _ hu
    have eq := unique pub hu
    subst u
    exact ⟨small,by simp⟩
  · refine ⟨false,_,rfl,ProcessTools.fork_issued parent.accepted parent.tool parent.nr false,
      True.intro,?_⟩
    intro t le pub
    exact ⟨Nat.le_of_not_lt (fun small => ok ⟨t,le,pub,small⟩),by simp⟩

theorem execReceipt (files : Files.History Spec.Runtime.large r.state k stop)
    (parent : ForkAt r k i f a j) (child : ExecAt r k j h p a) :
    ∃ ok, Receipt r k stop (h,p) (.direct i ⟨.exec Workspace.compiler (Workspace.argv a),ok⟩) := by
  have issue := (parent.child child).2.2
  by_cases ok : ∃ t ≤ stop, Files.Applied r.state h t ∧ (r.state t).cpu.GPR[0] = 0
  · obtain ⟨t,_,pub,zero⟩ := ok
    refine ⟨true,_,rfl,issue true,True.intro,?_⟩
    intro u _ hu
    have eq := unique pub hu
    subst u
    exact ⟨True.intro,fun _ => ⟨fun _ => zero,fun _ => rfl⟩⟩
  · refine ⟨false,_,rfl,issue false,True.intro,?_⟩
    intro t le pub
    have nz : (r.state t).cpu.GPR[0] ≠ 0 := fun zero => ok ⟨t,le,pub,zero⟩
    obtain ⟨_,born,_,_,before,_⟩ := child.birth
    have lo := Nat.le_trans parent.low (Nat.le_of_lt (Nat.lt_trans born.order before))
    have answer := (files.applied p h t lo le child.call (arguments_number child.args) pub).result
    refine ⟨?_,fun _ => ⟨fun h => Bool.noConfusion h,fun z => (nz z).elim⟩⟩
    change 2^63 ≤ (r.state t).cpu.GPR[0].toNat
    rcases answer with neg | success
    · exact negativeHigh neg
    · have number : (r.state h).cpu.GPR[0] = 23 := BitVec.eq_of_toNat_eq child.args.1
      unfold Files.Success at success
      rw [number] at success
      exact (nz (BitVec.eq_of_toNat_eq success.1)).elim

theorem noRows (tool : a.tool = .run) (empty : rows r k n (i+1) = []) :
    Invocation r k n i a := by
  refine ⟨{ pipe := false },?_⟩
  rw [empty]
  apply Matches.nil
  intro _
  simp [Workspace.invoke,tool]

theorem oneRow (parent : ForkAt r k i f a j) (single : rows r k n (i+1) = [(j,1)]) :
    Invocation r k n i a := by
  obtain ⟨ok,issued⟩ := parent.receipt (k+n)
  refine ⟨{ forked := ok, wired := false },?_⟩
  rw [single]
  simp only [Workspace.invoke,parent.tool,Bool.and_false,ite_true,Bool.false_eq_true,ite_false,
    List.map_cons,List.map_nil]
  exact .cons issued (.nil fun _ => rfl)

theorem twoRows (files : Files.History Spec.Runtime.large r.state k (k+n))
    (parent : ForkAt r k i f a j) (child : ExecAt r k j h p a)
    (both : rows r k n (i+1) = [(j,1),(h,p)]) : Invocation r k n i a := by
  obtain ⟨ok,issued⟩ := execReceipt files parent child
  obtain ⟨_,pub,pos,_⟩ := child.birth
  refine ⟨{ executed := ok },?_⟩
  rw [both]
  simp only [Workspace.invoke,parent.tool]
  exact .cons (parent.success pub pos) (.cons issued (.nil fun _ => rfl))

end Harness.Proofs.ProcessWorkRun
