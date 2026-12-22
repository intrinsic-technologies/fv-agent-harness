import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessToolsAccepted
import Harness.Proofs.ProcessWorkVisitsIsolationSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Next Call PipeHistory Attribution nr)

variable {r : KernelRun} {k n j l target : Nat} {who : Attribution} {s : CPU}

structure Target (r : KernelRun) (k n target : Nat) : Prop where
  lo : k ≤ target
  hi : target < k+n
  call : Call large r.state 1 target
  pipe : ProcessView.Endpoint r.state 1 target resultPipe true
  operation : nr r.state target = 1 ∨ nr r.state target = 3

theorem Target.user (h : Target r k n target) : User r.state target 1 :=
  ⟨h.call.1,h.call.2.1⟩

private theorem firstAfter (P : Nat → Prop) {j stop : Nat} (before : j < stop) (last : P stop) :
    ∃ l, j < l ∧ l ≤ stop ∧ P l ∧ ∀ t, j < t → t < l → ¬ P t := by
  induction stop using Nat.strongRecOn with
  | ind stop ih =>
    by_cases earlier : ∃ t, j < t ∧ t < stop ∧ P t
    · obtain ⟨t,left,right,ok⟩ := earlier
      obtain ⟨l,gt,le,hit,no⟩ := ih t right left ok
      exact ⟨l,gt,by omega,hit,no⟩
    · exact ⟨stop,before,Nat.le_refl _,last,
        fun t left right hit => earlier ⟨t,left,right,hit⟩⟩

theorem Target.next (h : Target r k n target) (kernel : Kernel) (cov : r.Covered (k+n))
    (user : User r.state j 1) (lt : j < target) :
    ∃ l, l ≤ target ∧ Next r.state 1 j l := by
  obtain ⟨l,order,bound,atL,gap⟩ := firstAfter (fun t => User r.state t 1) lt h.user
  have hi := h.hi
  have same := (ProcessTools.tools_pid kernel (cov.mono (show l ≤ k+n by omega)) atL).trans
    (ProcessTools.tools_pid kernel (cov.mono (show j ≤ k+n by omega)) user).symm
  exact ⟨l,bound,user,order,gap,atL,same⟩

abbrev commandPipe := Pipes.index _root_.JobChannel.Harness.Pipe.command

structure Quiet (r : KernelRun) (j : Nat) : Prop where
  command : Call large r.state 1 j → ProcessView.Endpoint r.state 1 j commandPipe false →
    nr r.state j = 0 ∨ nr r.state j = 2 → False
  result : Call large r.state 1 j → ProcessView.Endpoint r.state 1 j resultPipe true →
    nr r.state j = 1 ∨ nr r.state j = 3 → False

theorem Quiet.noCall (no : ¬ Call large r.state 1 j) : Quiet r j :=
  ⟨fun issued _ _ => no issued,fun issued _ _ => no issued⟩

theorem Quiet.strict (q : Quiet r j) (h : Target r k n target) (le : j ≤ target) : j < target :=
  Nat.lt_of_le_of_ne le (fun eq => by subst j; exact q.result h.call h.pipe h.operation)

theorem Quiet.streams (q : Quiet r j) (kernel : Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) (next : Next r.state 1 j l) (hi : l ≤ k+n) :
    Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
    Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result :=
  ⟨ProcessTools.taken_same (ProcessTools.command_issues kernel cov hist) next.start next.away
      (Nat.le_of_lt next.order) hi q.command,
    sent_same kernel cov hist next.start next.away (Nat.le_of_lt next.order) hi q.result⟩

theorem Request.quiet {pc : Nat} (req : Request s pc) (scratch : Harness.Proofs.ProcessWorkspace.ScratchIsolated r k n)
    (sample : ProcessTools.Sample r j 1 s) (lo : k ≤ j) (hi : j < k+n) : Quiet r j := by
  have number : nr r.state j = (gpr s 0).toNat := by rw [ProcessView.nr,sample.rax]
  have inside := req.number
  have stable : (gpr s 0).toNat ≠ 2 ∧ (gpr s 0).toNat ≠ 3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    omega
  have fd (io : gpr s 0 = 0 ∨ gpr s 0 = 1) : (r.state j).cpu.GPR[7].toNat = 2 := by
    have eq : (r.state j).cpu.GPR[7] = 2 := (sample.equal.regs.gpr 7).symm.trans (req.notChannel io)
    rw [eq]
    rfl
  constructor
  · intro issued endpoint op
    have zero : nr r.state j = 0 := by omega
    have reg : gpr s 0 = 0 := BitVec.eq_of_toNat_eq (number.symm.trans zero)
    exact (scratch j lo hi issued (fd (.inl reg))).1 endpoint
  · intro issued endpoint op
    have one : nr r.state j = 1 := by omega
    have reg : gpr s 0 = 1 := BitVec.eq_of_toNat_eq (number.symm.trans one)
    exact (scratch j lo hi issued (fd (.inr reg))).2 endpoint

end JobChannel.HTTPS.Agent.ProcessResults
