import Harness.Proofs.ProcessToolsMainReset
import Harness.Proofs.ProcessToolsOutput
import Harness.Proofs.ProcessToolsFirstReturn
import Harness.Proofs.ProcessToolsVisits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word natWord)
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next)
open ToolsShared ToolsArgs Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l left : Nat} {s t : CPU} {x : Word}

structure ReadBack (r : KernelRun) (k j l : Nat) (s t : CPU) (x : Word) (left : Nat) : Prop where
  active : Active r l 1 t
  ip : t.RIP = BitVec.add s.RIP (2#64)
  change : Changed s.external t.external (SpanAt x (min left 4096))
  regs : ∀ d ∈ unchangedRegs, gpr t d = gpr s d
  outcome :
    ((gpr t 0).toInt ≤ 0 ∧ Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command) ∨
    ∃ xs : Bytes, 0 < xs.length ∧ xs.length ≤ min left 4096 ∧
      gpr t 0 = word xs.length ∧ Resident t.external x xs ∧
      Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ++ xs

theorem receive (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (start : Active r j 1 s) (issue : ProcessTools.Issued r 1 j s)
    (ep : ProcessView.Endpoint r.state 1 j (Pipes.index .command) false)
    (req : ToolsElf.Issued s 0 x left) (area : Area x (min left 4096))
    (safe : 0x10000b670 ≤ x.toNat) : ReadBack r k j l s (guest r l) x left := by
  have op : ProcessView.nr r.state j = 0 :=
    congrArg BitVec.toNat (start.rax.trans req.number)
  have addr : (r.state j).cpu.GPR[6] = x := (start.equal.regs.gpr 6).symm.trans req.address
  have len : (r.state j).cpu.GPR[2].toNat = min left 4096 := by
    have e : (r.state j).cpu.GPR[2] = word (min left 4096) :=
      (start.equal.regs.gpr 2).symm.trans req.length
    rw [e,natWord (by omega)]
  have out : ∀ a, ProcessView.output (r.state j) 1 a →
      ProcessView.Buffer (r.state j) 1 x.toNat (min left 4096) a := by
    intro a
    unfold ProcessView.output
    unfold ProcessView.nr at op
    rw [op]
    change ProcessView.Buffer (r.state j) 1 (r.state j).cpu.GPR[6].toNat
      (min (r.state j).cpu.GPR[2].toNat 4096) a → _
    rw [addr,len,show min (min left 4096) 4096 = min left 4096 by omega]
    exact id
  have ret := call_return kernel cov pv lo hi next issue.call (by rw [op]; decide)
  obtain ⟨after,diff⟩ := issue.resumeOutput ret pv lo hi start.toSample area safe out
  refine ⟨after,after.ip.symm.trans (issue.returned ret.regs).1,diff,
    ret.kept start.toSample after.toSample,?_⟩
  obtain ⟨who,hist,pipe⟩ := pv.pipes
  have res := pipe 1 j l _ _ lo hi issue.call next
    (show ProcessView.nr r.state j = ProcessView.scalar false from op) ep
  rcases taken_read (command_issues kernel cov hist) hist next hi op res with
      ⟨same,err,_⟩ | ⟨xs,nz,eq,count,bound,_,data⟩
  · refine .inl ⟨?_,same⟩
    rw [← after.rax]
    rcases err with ⟨zero,_⟩ | ⟨fault,_⟩ | ⟨bad,_⟩
    · rw [zero]; decide
    · rw [fault]; decide
    · contradiction
  · rw [addr] at data
    rw [len] at bound
    refine .inr ⟨xs,List.length_pos_iff.mpr nz,bound,?_,?_,eq⟩
    · apply BitVec.eq_of_toNat_eq
      rw [← after.rax,count,natWord (by omega)]
    · exact (buffer_iff after.project after.maps (a := x) (bs := xs)
        (by unfold Area at area ⊢; omega)).mpr data

end JobChannel.HTTPS.Agent.ProcessTools.Main
