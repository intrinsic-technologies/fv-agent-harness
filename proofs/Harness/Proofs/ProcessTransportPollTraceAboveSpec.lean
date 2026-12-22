import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessTransportPollTailInterface
import Harness.Proofs.ProcessTransportPollTraceSpec
import Harness.Proofs.LibFootAbove

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TracePollOnlineAbove : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {params : Peer},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0x75d (d+35) (pcAt j :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → PeerAt s params → z.phase = .online →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 280 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ Poll.Online s u j vs cfg z z' ∧
        CleanLow r i l ∧ LibFoot.Above r i l (stackPtr s).toNat

theorem TracePollOnlineAbove.forget (h : TracePollOnlineAbove) : TracePollOnline := by
  intro r k i t d j s vs cfg z params run ki it before reach frame access route sock peer online
    limit safe target room
  rcases h (d := d) (j := j) run ki it before reach frame access route sock peer online
      limit safe target room with cut | ⟨l,il,lt,steps,strict,u,w,last,reachable,result,clean,_⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,strict,u,w,last,reachable,result,clean⟩

namespace Poll

def TraceTailCallAbove : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {root s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z₀ z : Socket},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame root 0x75d (d+35) (pcAt j :: vs) →
    (Point root s cfg z₀ z 0xab9 (d+26) (pcAt j :: vs) ∨
      Failed root s cfg z₀ z (d+26) (pcAt j :: vs)) →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 280 ≤ (stackPtr root).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧
        (z₀.phase = .online → Online root u j vs cfg z₀ z') ∧
        (z₀.phase = .sentSyn → j = 0x3b1 → Opening root u vs cfg z₀ z') ∧
        CleanLow r i l ∧ LibFoot.Above r i l (stackPtr root).toNat

end Poll

end JobChannel.HTTPS.Agent.ServiceElf.Transport
