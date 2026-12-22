import Harness.Proofs.HelperSitesFrame
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem HelperSites.ret (p : Horizon r k t) (returns : RetStep) (i : Nat)
    (pin : Slice image i [0xc3])
    (size : siteLength i = 1 := by rfl)
    (access : siteAccess i = .ret := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := by
    have ok := h.operand
    rw [access] at ok
    exact ok
  have out := returns (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl,operand.1.perms.1⟩,operand.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

theorem syscall2HelpersOf (stack : StackStep) (returns : RetStep) : Syscall2Helpers := by
  intro r k t p _
  have pop : ExecutesSite r t 0xef5 :=
    HelperSites.restore p stack 0xef5 (Ops.pinnedef5 (σ := Slot.Mem) (by decide))
  have ret : ExecutesSite r t 0xef6 :=
    HelperSites.ret p returns 0xef6 (Ops.pinnedef6 (σ := Slot.Mem) (by decide))
  exact ⟨HelperSites.syscall2Entry p stack,
    SiteRange.join (SiteRange.one (b := 0xef6) pop (by decide +kernel))
      (SiteRange.one (b := 0xef7) ret (by decide +kernel))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
