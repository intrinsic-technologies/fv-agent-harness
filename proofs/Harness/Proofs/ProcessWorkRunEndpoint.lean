import Harness.Proofs.ProcessWorkRunOpening
import Harness.Proofs.ProcessDisclosureCorridor
import Harness.Proofs.ChildCreatePendingSpec
import Harness.Proofs.ProcessResultPumpPartial

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessDisclosure Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Endpoint nr link)
open Kernel.Spec.Platform (ramReadU32)

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i j h d : Nat} {first : ResultIO.Event} {es : List ResultIO.Event}
    {row : ResultIO.Row} {f : Frame} {write : Bool}

theorem pipeFd (endpt : ResultIO.PipeEnd r j 1 d row write) :
    ToolIO.PipeFd (r.state j) 1 d := by
  obtain ⟨fd,o,num,desc,kind,_⟩ := endpt
  refine ⟨fd,o,num.symm,desc,?_⟩
  change KernelRamfs.kind (fsRam r j) o ∈ [3,4]
  rw [kind]
  cases write <;> decide

theorem notBoot (user : FirstUser r.state k) (lo : k ≤ first.issue) (hi : first.issue ≤ j)
    (created : ResultIO.Created r first row) (reader : ResultIO.PipeEnd r j 1 d row false)
    (arg : (r.state j).cpu.GPR[7].toNat = d) :
    ¬ Endpoint r.state 1 j (Pipes.index JobChannel.Harness.Pipe.command) false := by
  rintro ⟨⟨_,start,_,boot,alive⟩,fd,o,num,desc,_,object⟩
  have eq := user.unique boot
  subst start
  obtain ⟨fd',o',num',desc',_,object'⟩ := reader
  have fdEq : fd = fd' := Fin.ext (num.trans (arg.trans num'.symm))
  subst fd'
  have oEq : o = o' := by
    apply Fin.ext
    exact Nat.add_right_cancel (desc.1.symm.trans desc'.1)
  subst o'
  have same : row.val = (Pipes.index JobChannel.Harness.Pipe.command).val := object'.symm.trans object
  have running := alive first.issue lo hi
  have idle := created.2.2.1
  change (ramReadU32 (r.state first.issue).cpu.external
    (Transport.pipeAddr link row.val + 0)).toNat = 0 at idle
  rw [same,show ∀ x : BitVec 64, x + 0 = x from fun x => BitVec.add_zero x,running] at idle
  exact (by decide : ¬ (1 : UInt32).toNat = 0) idle

theorem pastSincePipe (past : Past r k h i f (first :: es))
    (lo : first.resume ≤ j) (hi : j < h) (issue : Call large r.state 1 j) :
    ∃ e ∈ es, e.issue = j := by
  obtain ⟨⟨start,_,left,_⟩,next,_⟩ := past.calls.2.1 first (.head _)
  have lower := next.order
  have current := Capture.currentBetween (j := j) (by omega) (Nat.le_of_lt hi) left past.current
  obtain ⟨e,mem,atJ⟩ := past.calls.2.2 j ⟨by omega,hi,current,issue⟩
  rcases List.mem_cons.mp mem with eq | tail
  · subst e; omega
  exact ⟨e,tail,atJ⟩

theorem priorKept (past : Past r k h i f (first :: es))
    (keeps : ∀ e ∈ es, Capture.KeepsSlot r d e.issue) :
    ∀ j, first.resume ≤ j → j < h → Call large r.state 1 j → Capture.KeepsSlot r d j := by
  intro j lo hi call
  obtain ⟨e,mem,rfl⟩ := pastSincePipe past lo hi call
  exact keeps e mem

theorem pendingEnd (retained : Capture.PendingRetention r k n)
    (past : Past r k h i f (first :: es)) (hi : h ≤ k+n)
    (user : ProcessView.User r.state h 1)
    (call : Capture.PipeCall r first) (free : Capture.FreePair r first.issue)
    (created : ResultIO.Created r first row)
    (keeps : ∀ e ∈ es, Capture.KeepsSlot r (if write then 3 else 2) e.issue) :
    ResultIO.PipeEnd r h 1 (if write then 3 else 2) row write := by
  obtain ⟨⟨lo,_,_,issued⟩,next,before⟩ := past.calls.2.1 first (.head _)
  exact retained first row h write ⟨lo,issued,next,Nat.le_trans before hi⟩ call free created
    hi user before (priorKept past keeps)

theorem pumpEnd (retained : Capture.PendingRetention r k n) (start : FirstUser r.state k)
    (past : Past r k h i f es) (hi : h ≤ k+n) (user : ProcessView.User r.state h 1)
    (context : ProcessResults.Run.PumpPrefix r k es) :
    ToolIO.PipeFd (r.state h) 1 2 ∧ ((r.state h).cpu.GPR[7].toNat = 2 →
      ¬ Endpoint r.state 1 h (Pipes.index JobChannel.Harness.Pipe.command) false) := by
  obtain ⟨first,fork,shut,row,prev,rfl,opened,pump⟩ := context
  have reader := pendingEnd (write := false) retained past hi user opened.pipe opened.free
    opened.created (by
      intro e mem
      rcases List.mem_cons.mp mem with eq | mem
      · subst e
        exact .inl opened.forked.1.1
      rcases List.mem_cons.mp mem with eq | tail
      · subst e
        exact .inr (.inr (.inr ⟨opened.shutNr,by
          change shut.fd r ≠ 2
          rw [opened.shutFd]
          decide⟩))
      rcases pump e tail with read | poll
      · exact .inr (.inl read.1)
      exact .inr (.inr (.inl poll)))
  have firstCall := past.calls.2.1 first (.head _)
  exact ⟨pipeFd reader,notBoot start firstCall.1.1 (Nat.le_of_lt firstCall.1.2.1)
    opened.created reader⟩

end Harness.Proofs.ProcessWorkRun
