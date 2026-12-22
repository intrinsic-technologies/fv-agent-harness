import Harness.Proofs.ServiceSecureNetwork
import Harness.Proofs.ServiceSecureFree
import Harness.Proofs.ServiceStepsEntry
import Harness.Proofs.ProcessTransportCursorStart
import Harness.Proofs.ProcessTransportRecvFrame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Retry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : Slot.CPU} {i j m n : Nat} {vs : List Word} {ra : Word}

structure NetworkEntry (s : Slot.CPU) (j n : Nat) (ra : Word) : Prop where
  frame : Launch.Machine.Frame s j n [ra]
  globalAccess : GlobalAccess s
  high : globalEnd + 8*n ≤ (stackPtr s).toNat

theorem networkEntry (p : Point s i (m+1) vs) (live : Slot.Backed s.external.ram)
    (call : Pushed s t j ra) (space : globalEnd + 8*n + 8 ≤ (stackPtr s).toNat) :
    NetworkEntry t j n ra := by
  obtain ⟨pt,d,_,dist⟩ := p.push call
  have high : globalEnd + 8*n ≤ (stackPtr t).toNat := by omega
  have top := Transport.stackTopBound (s := t) ⟨pt.bank.used.1.low,pt.bank.used.1.mem⟩
  have free : Lower s (stackPtr t) n := live.lower high (by omega)
  exact ⟨⟨pt.mapped,p.wide,pt.ready,pt.rip,free.move d.change,
    pt.bank.used.1,pt.bank.used.2.1,trivial⟩,(GlobalAccess.backed live).keep d.change,high⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Retry
