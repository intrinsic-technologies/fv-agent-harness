import Harness.Proofs.ProcessResultsSample
import Harness.Proofs.ProcessResultsResume
import Harness.Proofs.ProcessToolsIssue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Runtime
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open ProcessTools (Active)
open Controller (word natWord)

variable {r : KernelRun} {k n j l pc : Nat} {s t : CPU} {addr : Word} {xs : Bytes}

def Outcome (r : KernelRun) (k n j l : Nat) (t : CPU) (part : Bytes) : Prop :=
  (gpr t 0).toInt ≤ 0 ∨
    Published r k n j ∧
    Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result ++ part ∧
    gpr t 0 = word part.length

private theorem resumed (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (active : Active r j 1 s) (start : ProcessTools.Issued r 1 j s)
    (op : ProcessView.nr r.state j = 1) (site : Binary.Site ToolsElf.outputCode s pc) :
    ∃ t, Active r l 1 t ∧ Returned s t pc := by
  have noOut : ∀ a, ¬ ProcessView.output (r.state j) 1 a := by
    intro a
    unfold ProcessView.output
    unfold ProcessView.nr at op
    rw [op]
    exact id
  obtain ⟨back,now⟩ := start.resume kernel cov pv lo hi next (by rw [op]; decide) noOut active.toSample
  refine ⟨_,now,⟨now.ready,?_,site.wide,CodeIn.of_external_eq rfl site.text⟩,rfl,?_⟩
  · change (r.state l).cpu.RIP = pcAt (pc+2)
    rw [(start.returned back.regs).1,site.rip]
    change pcAt pc + 2 = pcAt (pc+2)
    unfold pcAt
    rw [BitVec.ofNat_add]
    simp [BitVec.add_assoc]
  · intro d lt nz n1 n11
    have a : d.toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
    have b : d.toNat ≠ 1 := fun eq => n1 (BitVec.eq_of_toNat_eq eq)
    have c : d.toNat ≠ 11 := fun eq => n11 (BitVec.eq_of_toNat_eq eq)
    change (r.state l).cpu.GPR[d.toNat].setWidth 64 = s.GPR[d.toNat].setWidth 64
    rw [back.regs.gpr _ lt a,ite_eq_right b,ite_eq_right c]
    exact congrArg (fun x : Word => x.setWidth 64) (active.equal.regs.gpr ⟨d.toNat,lt⟩).symm

theorem delivery (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (active : Active r j 1 s) (call : Call large r.state 1 j)
    (ep : ProcessView.Endpoint r.state 1 j resultPipe true)
    (image : Loaded s.external) (site : pc ∈ ProcessTools.syscallSites)
    (req : Issuing s pc addr xs.length) (area : Area addr xs.length)
    (buf : Resident s.external addr xs) :
    ∃ t, Active r l 1 t ∧ Returned s t pc ∧ Outcome r k n j l t (xs.take 4096) := by
  have stop := Nat.lt_of_lt_of_le next.order hi
  obtain ⟨op,_,len,data⟩ := issued active.toSample.project active.maps (req.physical active.toSample).call area buf
  rcases active.issue kernel cov pv lo stop image site req.site.rip with ⟨miss,_⟩ | start
  · exact (miss call).elim
  obtain ⟨t,now,ret⟩ := resumed kernel cov pv lo hi next active start op req.site
  refine ⟨t,now,ret,?_⟩
  obtain ⟨who,hist,pipe⟩ := pv.pipes
  have res : ProcessView.PipeResult who large r.state k 1 j l resultPipe true :=
    pipe 1 j l resultPipe true lo hi call next
      (show ProcessView.nr r.state j = ProcessView.scalar true from op) ep
  unfold Outcome
  rw [← now.toSample.rax]
  rcases res with ⟨err,_,_⟩ | ⟨q,ql,ys,cm,owner,src,copy,count,_,_⟩
  · left
    rcases err with ⟨zero,_⟩ | ⟨fault,_⟩ | ⟨_,closed,_⟩
    · rw [zero]; decide
    · rw [fault]; decide
    · rw [closed]; decide
  · have eq := copied_eq copy len data
    subst ys
    refine .inr ⟨⟨q,Nat.lt_of_lt_of_le ql hi,_,cm,src⟩,
      sent_once kernel cov hist next.start next.away hi op ql cm owner src,?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [count,natWord (by rw [List.length_take]; omega)]

end JobChannel.HTTPS.Agent.ProcessResults
