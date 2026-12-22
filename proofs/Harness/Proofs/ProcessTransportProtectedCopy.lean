import Harness.Proofs.ProcessTransportProtectedStack
import Harness.Proofs.HighAdmitProtectedCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (libSpill)
open Secure.Setup (prefixChange prefixData)

private theorem spillAbovePage {σ : Type} {s : X86.State σ}
    (low : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    Launch.Machine.srcEnd ≤ (pushAddr s).toNat := by
  rw [pushAddr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
  change Launch.Machine.srcEnd ≤ (stackPtr s).toNat - 8
  omega

theorem protectedStackMemcpyRet : ProtectedStackMemcpyRet := by
  intro σ mem bindings trans event model data sep stack s xs j h l input len small safe
    low dst fit target ret
  refine protectedMemcpyRetWith (spillAbovePage low) (by rw [ret]; exact target) ?_
    h l input len small safe
  intro k lt
  unfold CopyArea
  refine .inr (.inr ?_)
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport
