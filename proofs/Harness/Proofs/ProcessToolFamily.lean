import Harness.Proofs.ProcessToolAncestry
import Harness.Proofs.ProcessToolOpen

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n j : Nat} {p : Fin 16}

def Births (r : KernelRun) (k stop : Nat) : Prop :=
  ∀ q : Fin 16, ∀ j, 3 ≤ q.val → k ≤ j → j ≤ stop → User r.state j q →
    ∃ p f t, k ≤ f ∧ t < j ∧ Call Spec.Runtime.large r.state p f ∧ nr r.state f = 22 ∧
      Files.Applied r.state f t ∧ 0 < (r.state t).cpu.GPR[0].toInt ∧
      (pid r.state t q).toNat = (r.state t).cpu.GPR[0].toNat ∧
      pid r.state t q = pid r.state j q ∧ (p = 1 ∨ 3 ≤ p.val)

def ExecIssues (r : KernelRun) (k stop : Nat) : Prop :=
  ∀ h q, k ≤ h → h < stop → Transport.entered Spec.Runtime.large r.state h q →
    ToolsImage r k h q → (r.state h).cpu.GPR[0] = 23 →
      ∃ i f a, Accepted r k h i f a ∧ a.tool = .run ∧ RunChild r k h i f a q ∧
        Arguments (r.state h) q (.exec Workspace.compiler (Workspace.argv a))

theorem child_image
    (births : Births r k (k+n)) (execs : ExecIssues r k (k+n))
    (sequence : ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
      ∃ request, Issued r k j p request)
    (child : 3 ≤ p.val) (lo : k ≤ j) (hi : j ≤ k+n) (user : User r.state j p) :
    ToolsImage r k j p ∨ Launched r k j p := by
  induction j using Nat.strongRecOn generalizing p with
  | ind j ih =>
    by_cases earlier : ∃ h t, k ≤ h ∧ t < j ∧ Transport.entered Spec.Runtime.large r.state h p ∧
        pid r.state h p = pid r.state j p ∧ (r.state h).cpu.GPR[0] = 23 ∧
        Files.Applied r.state h t ∧ (r.state t).cpu.GPR[0] = 0
    · obtain ⟨h,t,lower,before,entry,same,number,applied,ok⟩ := earlier
      have order := Nat.lt_trans applied.order before
      right
      rcases ih h order child lower (by omega) ⟨entry.1,entry.2.1⟩ with image | run
      · obtain ⟨i,f,a,accepted,tool,root,args⟩ :=
          execs h p lower (by omega) entry image number
        exact ⟨i,f,a,h,p,t,accepted,tool,lower,root,entry,args,applied,ok,.self before same⟩
      · exact launched_later run order same
    obtain ⟨parent,h,t,lower,before,entry,number,applied,positive,result,same,role⟩ :=
      births p j child lo hi user
    have call : (r.state h).cpu.GPR[0] = 22 := BitVec.eq_of_toNat_eq number
    have order := Nat.lt_trans applied.order before
    rcases role with main | descendant
    · subst parent
      exact .inl (.inr ⟨child,⟨h,t,lower,before,entry,call,applied,
        result.symm.trans (congrArg UInt32.toNat same)⟩,earlier⟩)
    rcases ih h order descendant lower (by omega) ⟨entry.1,entry.2.1⟩ with image | run
    · have main := tools_fork_parent sequence lower (by omega) entry image call
      subst parent
      exact False.elim ((by decide : ¬ 3 ≤ (1 : Fin 16).val) descendant)
    · exact .inr (launched_fork run entry call applied before positive child result.symm same)

theorem child_read {o : Files.Description} {u : Files.Inode}
    (births : Births r k (k+n)) (execs : ExecIssues r k (k+n))
    (sequence : ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
      ∃ request, Issued r k j p request)
    (child : 3 ≤ p.val) (lo : k ≤ j) (hi : j < k+n)
    (entry : Transport.entered Spec.Runtime.large r.state j p)
    (read : (r.state j).cpu.GPR[0] = 0)
    (file : Files.File (r.state j) p (r.state j).cpu.GPR[7].toNat o u) :
    ReadCommand r k j p u := by
  rcases child_image births execs sequence child lo (Nat.le_of_lt hi) ⟨entry.1,entry.2.1⟩ with
    image | run
  · have main := tools_read_parent sequence lo hi entry image read file
    subst p
    exact False.elim ((by decide : ¬ 3 ≤ (1 : Fin 16).val) child)
  · exact launched_read run u

theorem direct_read {i h : Nat} {f : JobChannel.Harness.Frame} {a : Tools.Action}
    {o : Files.Description} {u : Files.Inode}
    (accepted : Accepted r k h i f a) (tool : a.tool = .readFile)
    (unchanged : Pipes.taken r k (j-k) .command = Pipes.taken r k (h-k) .command)
    (opened : ∃ v, OpenedAt r k j 1 (r.state j).cpu.GPR[7].toNat v (Workspace.work a.first) h)
    (file : Files.File (r.state j) 1 (r.state j).cpu.GPR[7].toNat o u) :
    ReadCommand r k j 1 u := by
  obtain ⟨v, ready⟩ := opened
  obtain ⟨t,d,lt,_,_,_,_,stable⟩ := ready.2.2.2.2
  have eq := (file_unique file (stable j (Nat.le_of_lt lt) (Nat.le_refl _)).1).2
  subst v
  refine ⟨i,f,a,h,accepted,.inl ⟨rfl,tool,?_,ready⟩⟩
  unfold Current frames
  rw [unchanged]
  exact accepted.1

end Harness.Proofs.ProcessToolFiles
