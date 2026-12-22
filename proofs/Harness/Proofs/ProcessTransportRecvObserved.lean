import Harness.Proofs.ProcessTransportRecvPhysical
import Harness.Proofs.ProcessTransportRecvLibrary
import Harness.Proofs.ProcessTransportRecvProtection
import Harness.Proofs.ProcessTransportCursorLift

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (mbedReturn bioArguments WireFromTls)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig} {z z' : Socket}

structure Observed (s u : Slot.CPU) (cfg : FilterConfig) (z z' : Socket) : Prop where
  back : mbedReturn s u
  saved : Kept s u
  same : Poll.Preserved z z'
  online : z'.phase = .online
  access : ∃ q, Recv.NetworkAt u cfg z' q
  dead : Dead s → Dead u
  writes : Recv.CallbackOutput s s u

theorem Completed.observed (ret : Completed s u cfg z z')
    (link : Linked r k n t cfg z' u) :
    Observed s (Slot.cpu r (k+n)) cfg z z' := by
  have b := link.toBoundary
  have ch : Binary.Change u (Slot.cpu r (k+n)) 0x100060130 0x100060130 :=
    ⟨b.liftChange.rights,fun x _ => b.bytes x⟩
  have sp : stackPtr (Slot.cpu r (k+n)) = stackPtr u := b.liftGpr 4
  obtain ⟨q,net⟩ := ret.access
  refine ⟨⟨b.liftIp.trans ret.rip,sp.trans ret.stack⟩,?_,ret.same,ret.online,
    ⟨q,net.above link.reach ch (Nat.le_refl _)⟩,fun d => (ret.dead d).preserve b.liftSame,
    ret.writes.join (.change ch (by intro x lo hi; omega))⟩
  intro i keep
  have small : i.toNat < 16 := by
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at keep
    rcases keep with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (b.liftGpr i small).trans (ret.saved i keep)

theorem service {entry : Slot.CPU} {p : Peer} (cut : Horizon r k t)
    (view : ViewAt r k t) (sim : Simulates r k t) (network : Recv.NetworkCalls r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online)
    (net : Recv.NetworkAt s cfg z p) (args : bioArguments entry s)
    (here : Http.Cpu.At s 0x1685) :
    WireFromTls r t ∨ ∃ m v y, n < m ∧ Linked r k m t cfg y v ∧ Completed s v cfg z y ∧
      Observed s (Slot.cpu r (k+m)) cfg z y ∧ NoSend r (k+n) (k+m) := by
  rcases physical cut view sim network link online net args here with done |
      ⟨m,v,y,lt,last,ret,silent⟩
  · exact .inl done
  · exact .inr ⟨m,v,y,lt,last,ret,ret.observed last,silent⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
