import Harness.Proofs.ProcessTransportSendRoutineSpec
import Harness.Proofs.ProcessTransportSendRoutineControl
import Harness.Proofs.ProcessTransportSendRoutineRegisters
import Harness.Proofs.ProcessTransportSendRoutineRanges
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem SendBlock.site1684 {r : KernelRun} {k t : Nat} (p : Horizon r k t) (rule : RetStep) :
    ExecutesSite r t 0x1684 := by
  intro j s u bytes h
  have pin : Slice image 0x1684 [0xc3] := Ops.pinned1684 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

open SendBlock in
theorem sendBlockSitesOfForms (stack : StackStep) (call : CallRelStep) (ret : RetStep)
    (alu : RegAluSteps) (logic : RegLogicSteps) (cond : CondStep)
    (load : ReadAlu.CmpR64M64) (branch : JccRel8Step) : SendBlockSites := by
  intro r k t i p _ lo hi
  have entries : SendBlockEntries r t :=
    ⟨site1630 p stack, site1631 p, site1634 p stack, site1636 p stack,
     site1637 p, site163a p, site163d p call, site1642 p, site1645 p,
     site164a p logic, site164d p branch, site164f p load, site1656 p branch,
     site1658 p load, site165f p branch, site1661 p, site1664 p, site1667 p call,
     site166c p, site166f p alu, site1672 p, site1677 p cond, site167a p logic,
     site167d p cond, site1680 p stack, site1681 p stack, site1683 p stack, site1684 p ret⟩
  intro j s u bytes input
  exact entries.range i lo hi input

end JobChannel.HTTPS.Agent.ServiceElf.Transport
