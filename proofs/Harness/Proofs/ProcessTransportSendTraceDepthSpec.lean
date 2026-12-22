import Harness.Proofs.ProcessTransportSendTraceSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TraceSendSegmentDepth : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {act : _root_.Harness.Proofs.Headline.Transport.Action}
    {stamp : JobChannel.Network.TCP.Stamp} {bs : JobChannel.Bytes},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0x3f4 (d+19) (pcAt j :: vs) →
    GlobalAccess s → SendRoute s cfg → StampAt s stamp → SendArgs s stamp bs →
    Segment cfg z act (JobChannel.Network.TCP.packet cfg stamp bs) →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 152 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u, ∃ ok : Bool, Boundary r l u ∧
        Reach cfg (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) ∧
        SendResult s u j vs cfg ok ∧ CleanLow r i l ∧
        ServiceTrace.During (fun q => serviceUser r q = true →
          (stackPtr (slotCpu r q)).toNat ≤ (stackPtr s).toNat) i l ∧
        LibFoot.Above r i l (stackPtr s).toNat

def TracePushIdleDepth : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0xceb (d+5) (pcAt j :: vs) → DataReadable s netState 4 →
    (memLoad s.external netState 32 ≠ 2 ∧ memLoad s.external netState 32 ≠ 3) →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u, Boundary r l u ∧ Reach cfg z ∧
        Launch.Machine.Frame u j 0 vs ∧ Kept s u ∧
        stackPtr u = stackPtr s + 8 ∧ gpr u 0 = 0 ∧
        Binary.Change s u ((stackPtr s).toNat-40) (stackPtr s).toNat ∧ CleanLow r i l ∧
        ServiceTrace.During (fun q => serviceUser r q = true →
          (stackPtr (slotCpu r q)).toNat ≤ (stackPtr s).toNat) i l ∧
        LibFoot.Above r i l (stackPtr s).toNat

def TracePushOnlineDepth : Prop :=
  ∀ {r : KernelRun} {k i t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {params : Peer},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s → Reach cfg z →
    Launch.Machine.Frame s 0xceb (d+25) (pcAt j :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → PeerAt s params → z.phase = .online →
    (pcAt j).toNat < 0x100004c6e → SafeReturn (pcAt j) → ProtectedOffset j →
    Launch.Machine.srcEnd + 200 ≤ (stackPtr s).toNat →
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ Push.Online s u j vs cfg z z' ∧ CleanLow r i l ∧
        ServiceTrace.During (fun q => serviceUser r q = true →
          (stackPtr (slotCpu r q)).toNat ≤ (stackPtr s).toNat) i l ∧
        LibFoot.Above r i l (stackPtr s).toNat

theorem TraceSendSegmentDepth.forget (h : TraceSendSegmentDepth) : TraceSendSegment := by
  intro r k i t d j s vs cfg z act stamp bs run ki it start reach frame access route
    fields args seg limit safe target room
  rcases h (d := d) (j := j) run ki it start reach frame access route fields args seg limit safe target room with
    cut | ⟨l,il,lt,steps,later,u,ok,last,live,result,clean,_,above⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,later,u,ok,last,live,result,clean,above⟩

theorem TracePushIdleDepth.forget (h : TracePushIdleDepth) : TracePushIdle := by
  intro r k i t d j s vs cfg z run ki it start reach frame rd skip limit safe target room
  rcases h (d := d) (j := j) run ki it start reach frame rd skip limit safe target room with
    cut | ⟨l,il,lt,steps,later,u,last,live,fr,kept,sp,zero,delta,clean,_,above⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,later,u,last,live,fr,kept,sp,zero,delta,clean,above⟩

theorem TracePushOnlineDepth.forget (h : TracePushOnlineDepth) : TracePushOnline := by
  intro r k i t d j s vs cfg z params run ki it start reach frame access route socket peer
    online limit safe target room
  rcases h (d := d) (j := j) run ki it start reach frame access route socket peer online limit safe target room with
    cut | ⟨l,il,lt,steps,later,u,z',last,live,result,clean,_,above⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,later,u,z',last,live,result,clean,above⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
