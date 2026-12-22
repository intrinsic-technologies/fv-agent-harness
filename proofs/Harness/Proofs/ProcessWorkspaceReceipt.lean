import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessToolFds
import Harness.Proofs.ProcessToolsVisits
import Harness.Proofs.ProcessResultsCalls

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n i j : Nat} {f : Frame} {a : Tools.Action}
  {e : ResultIO.Event} {es : List ResultIO.Event}

theorem fileNumber_of_arguments {x : Kernel.Spec.Platform.PlatformState} {p : Fin 16}
    {op : Workspace.Op} (args : Arguments x p op) : FileNumber x p := by
  rcases arguments_number args with direct | ⟨fd,o,u,file⟩
  · unfold FileNumber
    simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
    rcases direct with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      first | exact .inl (by decide) | exact .inr (.inl (by decide))
  · have noPipe := file_not_pipe file
    simp only [List.mem_cons,List.not_mem_nil,or_false] at fd
    unfold FileNumber
    rcases fd with h | h | h | h | h <;> rw [h] <;>
      first | exact .inl (by decide) | exact .inr (.inr (.inl ⟨by decide,noPipe⟩))

private theorem current_between {h l : Nat} (left : Current r k h i f)
    (right : Current r k j i f) (lo : h ≤ l) (hi : l ≤ j) :
    Current r k l i f := by
  have same := ProcessResults.same_command left right (Nat.le_trans lo hi)
  apply ProcessTools.current_later left
  obtain ⟨pre,eq⟩ := (Pipes.longer (show h-k ≤ l-k by omega) r k .command).2
  have le := (Pipes.longer (show l-k ≤ j-k by omega) r k .command).2.length_le
  rw [← same,← eq,List.length_append] at le
  have empty : pre = [] := List.length_eq_zero_iff.mp (by omega)
  rw [← eq,empty,List.append_nil]

theorem open_use {path : Workspace.Name} {fd : Nat}
    (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered j)
    (user : User r.state j 1) (past : ProcessResults.Past r k j i f es)
    (mem : e ∈ es) (opened : e.nr r = 4)
    (named : WorkPath (r.state e.issue) 1 (e.fd r) path)
    (ok : 0 ≤ e.code r) (value : (r.state e.resume).cpu.GPR[0].toNat = fd)
    (kept : ∀ d ∈ es, e.resume ≤ d.issue → d.nr r ∉ [5,23,25,28,29]) :
    OpenUse r k j fd path e.issue := by
  obtain ⟨⟨lo,hi,cur,call⟩,next,bound⟩ := past.calls.2.1 e mem
  have process := ProcessTools.tools_pid kernel (cov.mono (Nat.le_of_lt hi)) next.start
  have same := process.trans (ProcessTools.tools_pid kernel cov user).symm
  refine ⟨lo,call,BitVec.eq_of_toNat_eq opened,named,same,e.resume,bound,next,ok,value,?_⟩
  intro m low high issued
  have order := next.order
  have seen := current_between cur past.current (l := m) (by omega) (by omega)
  obtain ⟨d,hit,atM⟩ := past.calls.2.2 m ⟨by omega,high,seen,issued⟩
  subst m
  exact kept d hit low

theorem read_record {fd want : Nat}
    (past : ProcessResults.Past r k j i f es)
    (opened : Accepted r k e.issue i f a) (read : a.tool = .readFile)
    (use : OpenUse r k j fd (Workspace.work a.first) e.issue) :
    OpenRecord r k j 1 (.read fd want) := by
  obtain ⟨l,le,next,_⟩ := use.2.2.2.2.2
  have before := Nat.le_trans (Nat.le_of_lt next.order) le
  exact ⟨rfl,i,f,a,e.issue,opened,read,
    (ProcessResults.same_command opened.1 past.current before).symm,use⟩

theorem Receipt.fileCall {attempt : Workspace.Attempt}
    (receipt : Receipt r k (k+n) (e.issue,1) (.direct i attempt))
    (history : Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (lo : k ≤ e.issue) (hi : e.resume ≤ k+n)
    (call : Call large r.state 1 e.issue) (next : Next r.state 1 e.issue e.resume) :
    ResultIO.FileCall r k e attempt.op := by
  obtain ⟨b,hit,issued,record,_⟩ := receipt
  have eq : attempt = b := Option.some.inj hit
  subst b
  have number := issued_number issued
  have lt := next.order
  obtain ⟨t,before,applied,returned,_⟩ :=
    history.returned 1 e.issue e.resume lo hi call number next
  refine ⟨issued.2.2,descriptor_origin history outside kept (by omega) next.start record,
    t,before,applied,returned.symm,?_⟩
  intro ok
  unfold ResultIO.Event.code at ok
  rw [returned] at ok
  exact (history.applied 1 e.issue t lo (by omega) call number applied).result.resolve_left
    (Int.not_lt.mpr ok)

end Harness.Proofs.ProcessWorkspace
