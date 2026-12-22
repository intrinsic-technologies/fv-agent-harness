import Harness.Proofs.ServiceObservableNetworkSetup
import Harness.Proofs.ServiceObservableNetwork
import Harness.Proofs.ServiceMainSupply
import Harness.Proofs.ServiceSecureOpening
import Harness.Proofs.ServiceHttpFinish
import Harness.Proofs.ProcessTransportConnectLinked
import Harness.Proofs.ProcessTransportRecvBoundary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Retry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n t : Nat} {z : Socket}
    {s c u : Slot.CPU} {nic : MacAddr}

theorem SetupEntry.resume (entry : SetupEntry s (mac nic))
    (link : Linked r k n t { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (cut : Horizon r k t) (sim : Simulates r k t) (view : ViewAt r k t)
    (socket : SocketAt s z) (idle : z.phase = .idle)
    (before : Setup.State c 0x1559) (call : Pushed c s 0x27d (pcAt 0x155e))
    (room : globalEnd + 336 ≤ (stackPtr c).toNat) :
    let cfg := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      Setup.Saved c u ∧ Setup.State u 0x155e ∧ Slot.Backed u.external.ram ∧
      globalEnd + 336 ≤ (stackPtr u).toNat ∧ ConnectionData u cfg z ∧ z.phase = .idle := by
  rcases link.setupQuiet cut sim entry.frame entry.high entry.globalAccess socket entry.height
    entry.one entry.two entry.three entry.dest entry.source with done |
    ⟨m,v,lt,last,silent,back,ip,data,writes,kept⟩
  · exact .inl done
  obtain ⟨_,d,flags,dist⟩ := before.toPoint.push call
  have sp : stackPtr v = stackPtr c := by
    rw [back.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  have saved := Setup.Saved.stable (d.join (writes.delta.widen (by omega))) sp
    (flags.then writes.flags)
  have regs := thenKept (singleKept call.keep) kept
  have state : Setup.State v 0x155e := before.carry saved back.ready ip
    ((regs 3 (by decide)).trans before.bx) (regs 14 (by decide)) (regs 5 (by decide))
  exact .inr ⟨m,v,lt,last,silent,saved,state,last.backed view,by rw [sp]; exact room,data,idle⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Retry
