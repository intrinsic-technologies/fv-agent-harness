import Harness.Proofs.Transport.ReceiveRoutineBody
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem RecvBlock.Routine.at16fc {r : KernelRun} {k t : Nat}
    (cut : Horizon r k t) (step : RetStep) : ExecutesSite r t 0x16fc := by
  intro j s u bytes h
  have pin : Slice image 0x16fc [0xc3] := Ops.pinned16fc (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (bootPin r)
    (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl,operand.1.perms.1⟩,operand.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem receiveBlockSiteOfForms (stack : StackStep) (move : RegMove.Transport)
    (alu : RegAluSteps) (logic : RegLogicSteps) (cmov : CondStep) (branch : JccRel8Step)
    (call : CallRelStep) (mul : MulR64Step) (ret : RetStep) : ReceiveBlockSites := by
  intro r k t i cut _ lo hi
  have body := RecvBlock.Routine.sites cut stack move alu logic cmov branch call mul
    (RecvBlock.Routine.at16fc cut ret)
  intro j s u bytes h
  exact body.range i lo hi h

end JobChannel.HTTPS.Agent.ServiceElf.Transport
