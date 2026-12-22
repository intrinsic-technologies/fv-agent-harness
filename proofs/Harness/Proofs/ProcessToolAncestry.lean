import Harness.Proofs.ProcessToolFds

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k h t i j l : Nat} {p q : Fin 16}

def Launched (r : KernelRun) (k j : Nat) (p : Fin 16) : Prop :=
  ∃ i f a h q t, Accepted r k h i f a ∧ a.tool = .run ∧ k ≤ h ∧
    RunChild r k h i f a q ∧ Transport.entered Spec.Runtime.large r.state h q ∧
    Arguments (r.state h) q (.exec Workspace.compiler (Workspace.argv a)) ∧
    Files.Applied r.state h t ∧ (r.state t).cpu.GPR[0] = 0 ∧ ExecFamily r q h t j p

theorem launched_read (run : Launched r k j p) (u : Files.Inode) :
    ReadCommand r k j p u := by
  obtain ⟨index,f,a,b,root,c,accepted,tool,lo,origin⟩ := run
  exact ⟨index,f,a,b,accepted,.inr ⟨tool,lo,root,c,origin⟩⟩

theorem launched_fork
    (parent : Launched r k i p)
    (entry : Transport.entered Spec.Runtime.large r.state i p)
    (call : (r.state i).cpu.GPR[0] = 22)
    (applied : Files.Applied r.state i l) (before : l < j)
    (positive : (r.state l).cpu.GPR[0].toInt > 0)
    (child : 3 ≤ q.val)
    (born : (r.state l).cpu.GPR[0].toNat = (pid r.state l q).toNat)
    (same : pid r.state l q = pid r.state j q) : Launched r k j q := by
  obtain ⟨index,f,a,b,root,c,accepted,tool,lo,origin,exec,args,published,ok,family⟩ := parent
  exact ⟨index,f,a,b,root,c,accepted,tool,lo,origin,exec,args,published,ok,
    .fork family entry call applied before positive child born same⟩

private theorem family_later (family : ExecFamily r q h t i p)
    (order : i < j) (same : pid r.state i p = pid r.state j p) : ExecFamily r q h t j p := by
  cases family with
  | self before born => exact .self (Nat.lt_trans before order) (born.trans same)
  | fork previous entry call applied before positive child born held =>
    exact .fork previous entry call applied (Nat.lt_trans before order) positive child born (held.trans same)

theorem launched_later (run : Launched r k i p)
    (order : i < j) (same : pid r.state i p = pid r.state j p) : Launched r k j p := by
  obtain ⟨index,f,a,b,root,c,accepted,tool,lo,origin,exec,args,published,ok,family⟩ := run
  exact ⟨index,f,a,b,root,c,accepted,tool,lo,origin,exec,args,published,ok,
    family_later family order same⟩

theorem issued_parent {request : Workspace.Request} (issued : Issued r k j p request)
    (other : (r.state j).cpu.GPR[0] ≠ 23) : p = 1 := by
  cases request with
  | setup => exact issued.1
  | direct index a =>
    rcases issued.1 with main | ⟨path,args,op⟩
    · exact main
    have number := issued.2.2.1
    rw [op] at number
    apply False.elim
    apply other
    apply BitVec.eq_of_toNat_eq
    exact number
  | _ => exact False.elim issued

theorem file_issue {n : Nat}
    (sequence : ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
      ∃ request, Issued r k j p request)
    (lo : k ≤ j) (hi : j < k+n) (entry : Transport.entered Spec.Runtime.large r.state j p)
    (image : ToolsImage r k j p) (number : FileNumber (r.state j) p) :
    ∃ request, Issued r k j p request := by
  have member : (j,p) ∈ fileCalls r k n := mem_fileCalls.mpr ⟨lo,hi,entry,image,number⟩
  obtain ⟨idx,bound,atIndex⟩ := List.mem_iff_getElem.mp member
  apply sequence idx
  rw [List.getElem?_eq_getElem bound, atIndex]

theorem tools_fork_parent {n : Nat}
    (sequence : ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
      ∃ request, Issued r k j p request)
    (lo : k ≤ j) (hi : j < k+n) (entry : Transport.entered Spec.Runtime.large r.state j p)
    (image : ToolsImage r k j p) (call : (r.state j).cpu.GPR[0] = 22) : p = 1 := by
  have number : FileNumber (r.state j) p := by
    refine .inr (.inl ?_)
    rw [call]
    decide
  obtain ⟨request, issued⟩ := file_issue sequence lo hi entry image number
  exact issued_parent issued (by rw [call]; decide)

theorem tools_read_parent {n : Nat} {o : Files.Description} {u : Files.Inode}
    (sequence : ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
      ∃ request, Issued r k j p request)
    (lo : k ≤ j) (hi : j < k+n) (entry : Transport.entered Spec.Runtime.large r.state j p)
    (image : ToolsImage r k j p) (call : (r.state j).cpu.GPR[0] = 0)
    (file : Files.File (r.state j) p (r.state j).cpu.GPR[7].toNat o u) : p = 1 := by
  obtain ⟨request, issued⟩ :=
    file_issue sequence lo hi entry image (scalar_read_number call file)
  exact issued_parent issued (by rw [call]; decide)

end Harness.Proofs.ProcessToolFiles
