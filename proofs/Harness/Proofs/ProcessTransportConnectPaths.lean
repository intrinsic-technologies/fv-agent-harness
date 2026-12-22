import Harness.Proofs.ProcessTransportConnectResults
import Harness.Proofs.ProcessTransportConnectIterations

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s root : Slot.CPU} {pad : Word} {prior : Seed}

theorem Linked.netConnectPath (h : Linked r k n t cfg (netConnect z prior) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t)
    (entry : Fr s 0x2a3 41 [pcAt 0x1568])
    (room : globalEnd+328 ≤ (stackPtr s).toNat) (idle : z.phase = .idle)
    (data : ConnectionData s cfg z) :
    PollPath r k t cfg (∃ m u z' seed, n < m ∧ Linked r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ ConnectBack s u cfg z' ∧ Poll.Preserved (netConnect z seed) z') := by
  rcases h.connectStart p run view dispatch entry room idle data with
    done|⟨i,a,seed,lt,here,pre,back|⟨pad,point⟩⟩
  · exact .cut done
  · exact .returned ⟨i,a,netConnect z seed,seed,lt,here,pre,back,.refl _⟩
  refine (here.pollingLoop
      (go := fun u y => ConnectPoint s u pad cfg y 0x36c)
      (stop := fun u y => ConnectBack s u cfg y) point
      (fun link atU => link.connectIteration p run view dispatch ret atU)).bind ?_
  rintro ⟨m,u,z',hi,last,post,same,exit⟩
  exact .returned ⟨m,u,z',seed,by omega,last,pre.join post,exit,same⟩

theorem Linked.drainPath (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t)
    (atS : ClosePoint root s pad cfg z 0xbea ∨ ClosePoint root s pad cfg z 0xbd7) :
    PollPath r k t cfg (∃ m u z', Closed r k n m t cfg z' root u ∧ Poll.Preserved z z') := by
  rcases atS with ready|point
  · rcases h.closePublish p run view dispatch ret ready with done|out
    · exact .cut done
    exact .returned out
  refine (h.pollingLoop
      (go := fun u y => ClosePoint root u pad cfg y 0xbd7)
      (stop := fun u y => ClosePoint root u pad cfg y 0xbea) point
      (fun link atU => link.closeIteration p run view dispatch atU)).bind ?_
  rintro ⟨l,v,y,lt,here,pre,same,ready⟩
  rcases here.closePublish p run view dispatch ret ready with done|⟨m,u,z',last,post⟩
  · exact .cut done
  exact .returned ⟨m,u,z',last.before (Nat.le_of_lt lt) pre,same.trans post⟩

theorem Linked.netClosePath (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (ret : SendReturns r t)
    (entry : Fr s 0xba6 39 [pcAt 0x1878]) (room : globalEnd+312 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) :
    PollPath r k t cfg (∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ CloseBack s u cfg z z') := by
  rcases h.closeStart p run view dispatch entry room wait with
    done|dead|⟨l,v,pad,lt,here,pre,point⟩
  · exact .cut done
  · exact .returned dead
  refine (here.drainPath p run view dispatch ret point).bind ?_
  rintro ⟨m,u,y,last,same⟩
  exact .returned ⟨m,u,netClose y,(last.before (Nat.le_of_lt lt) pre).returned h entry wait.phase same⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
