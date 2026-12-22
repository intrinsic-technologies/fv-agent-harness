import Harness.Proofs.ProcessTransportPublish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

variable {act : _root_.Harness.Proofs.Headline.Transport.Action} {i j : Nat}

theorem Linked.sendSegment {stamp : JobChannel.Network.TCP.Stamp} {bs : JobChannel.Bytes}
    (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (ret : SendReturns r t)
    (frame : Launch.Machine.Frame s 0x3f4 (d+19) (pcAt j :: vs))
    (access : GlobalAccess s) (route : SendRoute s cfg) (fields : StampAt s stamp)
    (args : SendArgs s stamp bs) (seg : Segment cfg z act (JobChannel.Network.TCP.packet cfg stamp bs))
    (limit : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide) :
    WireFromTls r t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ Linked r k m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
      InsideBio r (k+n) (k+m) ∧ SendResult s u j vs cfg ok := by
  obtain ⟨a,ready,path,built⟩ := TxProgress.start frame access route fields args
  rcases h.walkBio p run path with done | ⟨l,le,atLoop,quiet⟩
  · exact .inl done
  rcases atLoop.sendLoop p run view dispatch ret seg ready built limit safe with done |
      ⟨m,u,ok,lt,last,after,res⟩
  · exact .inl done
  exact .inr ⟨m,u,ok,by omega,last,quiet.join after,res⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
